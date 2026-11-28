"""CCZ measurement and open-channel model adapter.
The historical method name unitary returns a 64-by-64 channel in this study.
"""
from __future__ import annotations
import os,sys
sys.dont_write_bytecode=True
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[key]='1'
from pathlib import Path
from dataclasses import dataclass,field
from types import SimpleNamespace
from collections import OrderedDict
import numpy as np
from scipy.linalg import qr
from full_plant import CCZPlant as FastPlant
from waveform_plant import CACHE,probe
from env import MODEL
PUBLIC = MODEL
POOL = MODEL/"response_pool.npz"
FAMILY='smooth_gain_detuning';S0=1495326;G0=3551400
def physical_family_basis(m):return m.basis[:,:6].copy()
def clip_correction(c,cap=.04):
    out=np.asarray(c,float).copy();norm=np.linalg.norm(out[:-1])
    if norm>cap:out[:-1]*=cap/norm
    out[-1]=np.clip(out[-1],-.05,.05);return out
base=SimpleNamespace(PHYSICAL_CAP=.04,BOUNDARY_CAP=.05,RISK_Z=1.6448536269514722,RISK_TOLERANCE=1e-6)
_PUBLIC_NOISE=None
def diagnostic_noise_covariance(name,shots):
    if _PUBLIC_NOISE is None:raise RuntimeError('public covariance not installed')
    assert name=='three_qubit_ccz'
    if shots==512:return _PUBLIC_NOISE.copy()
    raise ValueError('Only the 512-shot primary diagnostic is configured')
base.diagnostic_noise_covariance=diagnostic_noise_covariance
def berger_basis(m,rank):
    family=physical_family_basis(m);stacked=np.vstack((m.b@family,m.a@family));_,singular,vt=np.linalg.svd(stacked,full_matrices=False)
    return family@vt[:rank].T,singular,float(np.sum(singular[:rank]**2)/np.sum(singular**2))
def gsc_indicator_design(m,basis,oversample=2):
    response=m.full_rows@basis;rank=int(np.linalg.matrix_rank(response,tol=1e-8));assert rank==basis.shape[1]
    _,_,pivots=qr(response.T,pivoting=True,mode='economic');count=min(len(pivots),oversample*basis.shape[1])
    core=[int(x) for x in pivots[:basis.shape[1]]];strongest=np.argsort(-np.linalg.norm(response,axis=1))
    selected=np.array((core+[int(x) for x in strongest if int(x) not in core])[:count],int)
    h=response[selected];return selected,h,float(np.linalg.cond(h)),rank
def bayes_candidate_pool(m,basis,pool_size=128):
    response=m.full_rows@basis;norm=np.linalg.norm(response,axis=1);available=np.flatnonzero(norm>1e-9)
    _,_,pivots=qr(response[available].T,pivoting=True,mode='economic');core=[int(x) for x in available[np.array(pivots[:basis.shape[1]],int)]]
    strongest=np.argsort(-norm);ordered=np.array((core+[int(x) for x in strongest if int(x) not in core])[:pool_size],int)
    return ordered,response[ordered]

@dataclass
class Ledger:
    scale:float=1.;shots:int=0;gate_calls:int=0;settings:set=field(default_factory=set);weighted_depth:int=0;batches:int=0;full_propagations:int=0
    @property
    def shot_cap(self):return int(np.floor(S0*self.scale))
    @property
    def gate_cap(self):return int(np.floor(G0*self.scale))
    def can_add(self,shots,calls):return self.shots+shots<=self.shot_cap and self.gate_calls+calls<=self.gate_cap
    def add(self,shots,calls,settings,depth_sum,propagations=0):
        assert self.can_add(shots,calls);self.shots+=shots;self.gate_calls+=calls;self.settings.update(settings);self.weighted_depth+=depth_sum;self.batches+=1;self.full_propagations+=propagations
    def record(self):return {'shots':self.shots,'target_gate_calls':self.gate_calls,'distinct_settings':len(self.settings),'measurement_batches':self.batches,'full_model_propagations_online':self.full_propagations}

def closed_unitary(plant,theta):
    from scipy.linalg import expm
    h=plant.h0+np.einsum('k,mkij->mij',theta[:6],plant.dh)
    eigen,v=np.linalg.eigh(h);unitaries=np.einsum('mij,mj,mkj->mik',v,np.exp(-1j*eigen*plant.dt[:,None]),v.conj(),optimize=True)
    result=np.eye(8,dtype=complex)
    for u in unitaries:result=u@result
    return result

class Model:
    def __init__(self,mode='open',subdivisions=1):
        global _PUBLIC_NOISE
        self.mode=mode;self.plant=FastPlant(subdivisions);self.basis=self.plant.basis.copy();self.dimension=253;self.name='three_qubit_ccz'
        pool=np.load(POOL);geom=np.load(PUBLIC/'public_model.npz') if (PUBLIC/'public_model.npz').exists() else None
        self.states=pool['states'];self.observables=pool['observables'];self.target_unitary=self.plant.target
        self.nominal_unitary=np.load(CACHE)['endpoint'] if 'endpoint' in np.load(CACHE).files else closed_unitary(self.plant,np.zeros(7))
        if mode=='closed':
            self.a=pool['closed_original_response']@self.basis.T;self.full_rows=pool['closed_response']@self.basis.T
            self.b=pool['closed_gate_response']@self.basis.T;self.nominal_expectations=pool['closed_nominal_expectations'];_PUBLIC_NOISE=pool['closed_diagnostic_noise']
        else:
            assert geom is not None,'public model must be prepared first'
            self.a=geom['phase_response']@self.basis.T;self.full_rows=geom['pauli_response']@self.basis.T
            self.b=geom['open_gate_factor']@self.basis.T;self.nominal_expectations=geom['nominal_expectations'];_PUBLIC_NOISE=geom['phase_covariance']
        self.cache=OrderedDict();self.pinned={};self.backend_calls=0
        self.nominal_channel=self.unitary(np.zeros(253),0)
        self.nominal_coherence=self.coherence(self.nominal_channel,0)
    def clear_transient(self):self.cache.clear()
    def unitary(self,ambient,level):
        ambient=np.asarray(ambient,float)
        key=np.round(np.r_[ambient[:252],level],15).tobytes()
        if key in self.cache:self.cache.move_to_end(key);return self.cache[key]
        if self.mode!='open':raise ValueError('six adapter is open only')
        channel=self.plant.channel_full(ambient,level)
        self.backend_calls+=1;self.cache[key]=channel
        if len(self.cache)>512:self.cache.popitem(last=False)
        return channel
    def process_fidelity(self,ch,target):
        if ch.shape==(8,8):return float(abs(np.trace(target.conj().T@ch))**2/64)
        return float(np.vdot(np.kron(target.conj(),target),ch).real/64)
    def coherence(self,ch,frame):
        if ch.shape==(8,8):ch=np.kron(ch.conj(),ch)
        return self.plant.coherence(ch,frame)
    def diagnostic_exact(self,ambient,level):return probe(self.coherence(self.unitary(ambient,level),ambient[-1]))

def generated_drift(m,seed,scene):
    rng=np.random.default_rng(np.random.SeedSequence([seed,0,2026091914]));x=np.arange(63);v=np.zeros(253);phase=rng.uniform(0,2*np.pi)
    v[:63]=rng.normal()+.35*np.sin(2*np.pi*x/63+phase);v[189:252]=.7*rng.normal()+.35*np.cos(4*np.pi*x/63+phase)
    v[:-1]*=.03/np.linalg.norm(v[:-1]);v[-1]=rng.uniform(-.02,.02)
    if scene=='mixed_boundary':v[-1]=np.copysign(.04,v[-1] or 1.)
    return v

def sample_coherence(exact,shots,rng):
    measured=np.zeros_like(exact);counts=[]
    for idx in np.ndindex(exact.shape):
        values=[]
        for value in [exact[idx].real,exact[idx].imag]:
            count=int(rng.binomial(shots,.5*(1+float(np.clip(value,-.999999,.999999)))));counts.append(count);values.append(2*count/shots-1)
        measured[idx]=complex(*values)
    return measured,counts

