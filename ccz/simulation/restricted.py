"""Shared finite-library instrument; no hidden truth exposed to controllers."""
from env import MODEL
import numpy as np
from dataclasses import dataclass,field
from scipy.linalg import qr
from numba import njit
from functools import lru_cache
import common
import kernel_control_v2 as v2
from target_fallback import channel_check, fallback_candidate, nominal_coefficients
from fast_channel import rotate,noise
CHUNK=10000
G=None
def geometry():
    global G
    if G is None:G=dict(np.load(MODEL/'geometry.npz'))
    return G

@njit(cache=False)
def propagate_states(U,dt,rate,before,rhos,depth):
    C=rhos.copy()
    for n in range(depth):
        for j in range(len(dt)):
            for k in range(len(before)):
                if before[k]:C=noise(C,dt[j]*before[k],rate)
                C=rotate(C,U[j,k])
    return C

def state_outputs(plant,ambient,level,states,depth):
    h,dt=plant.arrays(ambient,level);e,V=np.linalg.eigh(h)
    phases=np.exp(-1j*e[:,None,:]*dt[:,None,None]*plant.coefficients[None,:,None])
    U=np.einsum('mij,msj,mkj->msik',V,phases,V.conj(),optimize=True)
    rho=np.einsum('si,sj->sij',states,states.conj()).transpose(0,2,1).reshape(len(states),64).T
    result=propagate_states(np.ascontiguousarray(U),dt,plant.rate0,plant.before,np.ascontiguousarray(rho),int(depth))
    return result.T.reshape(-1,8,8).transpose(0,2,1)

@dataclass
class Ledger:
    scale:float=1.; usage:np.ndarray=field(default_factory=lambda:np.zeros(4,dtype=int))
    per_setting:dict=field(default_factory=dict);queries:int=0
    def caps(self):return np.array([720000,1440000,1440000,720000])*self.scale
    def can(self,indices,batches):
        g=geometry();ix=np.asarray(indices,int);n=np.broadcast_to(np.asarray(batches,int),ix.shape)*CHUNK
        if (n<CHUNK).any():return False
        keys=set(self.per_setting)|set(ix.tolist())
        if len(keys)>8:return False
        if any(self.per_setting.get(int(i),0)+int(k)>int(240000*self.scale) for i,k in zip(ix,n)):return False
        costs=np.array([n.sum(),n@g['depth'][ix],n@g['prep'][ix],n@g['analysis'][ix]])
        return bool(np.all(self.usage+costs<=self.caps()+1e-6))
    def add(self,indices,batches):
        assert self.can(indices,batches),(self.record(),indices,batches)
        g=geometry();ix=np.asarray(indices,int);n=np.broadcast_to(np.asarray(batches,int),ix.shape)*CHUNK
        self.usage+=np.array([n.sum(),n@g['depth'][ix],n@g['prep'][ix],n@g['analysis'][ix]])
        for i,k in zip(ix,n):self.per_setting[int(i)]=self.per_setting.get(int(i),0)+int(k)
        self.queries+=1
    def record(self):return dict(zip(['supplemental_shots','supplemental_calls','prep_load','analysis_load'],self.usage.tolist()))|{'settings':len(self.per_setting),'pulse_queries':self.queries,'per_setting_shots':self.per_setting}

class Instrument:
    def __init__(self,model,theta,mismatch,seed,scene,stream,scale=1.,shared_channel=None):
        self.__model=model;self.__theta=theta.copy();self.__mismatch=mismatch
        self.ledger=Ledger(scale);self.records=[];self.cache={}
        self.rng=np.random.default_rng(np.random.SeedSequence([seed,scene,stream,int(1e4*mismatch),2026102201]))
        self.shared_channel=shared_channel
    def joint(self,correction,indices,batches=1,sparse=False):
        g=geometry();ix=np.asarray(indices,int);bs=np.broadcast_to(np.asarray(batches,int),ix.shape)
        self.ledger.add(ix,bs);c=np.asarray(correction);ambient=self.__theta-c
        key=np.round(c,15).tobytes()
        if sparse:
            assert len(set(g['depth'][ix]))==1
            out=state_outputs(self.__model.plant,ambient,self.__mismatch,g['states'][g['state'][ix]],int(g['depth'][ix[0]]))
        else:
            if key not in self.cache:
                self.cache[key]=self.shared_channel if self.shared_channel is not None and np.linalg.norm(c)==0 else self.__model.unitary(ambient,self.__mismatch)
            ch=self.cache[key];out=[]
            for idx in ix:
                psi=g['states'][g['state'][idx]];rho=np.outer(psi,psi.conj())
                out.append((np.linalg.matrix_power(ch,int(g['depth'][idx]))@rho.reshape(-1,order='F')).reshape(8,8,order='F'))
            out=np.array(out)
        observed=[]
        for j,(idx,batch) in enumerate(zip(ix,bs)):
            vectors=g['vectors'][g['analysis_index'][idx]]
            p=np.einsum('oi,ij,oj->o',vectors.conj(),out[j],vectors).real
            assert p.min()>-1e-10 and abs(p.sum()-1)<1e-8
            p=np.maximum(p,0);p/=p.sum();hist=self.rng.multinomial(int(batch)*CHUNK,p)
            y=g['parity']@hist/(int(batch)*CHUNK);observed.append(y)
            self.records.append({'index':int(idx),'library_id':int(g['library_id'][idx]),'batches':int(batch),'histogram':hist,'probabilities':p,'correction':self.__model.basis.T@c})
        return np.array(observed)

def posterior(phase,records):
    g=geometry();F=np.linalg.inv(g['prior']);z=np.zeros(7)
    F+=g['A'].T@np.linalg.solve(g['Rphase'],g['A']);z+=g['A'].T@np.linalg.solve(g['Rphase'],phase)
    for r in records:
        i=r['index'];n=r['batches']*CHUNK;H=g['response'][i];R=g['covariance'][i]/n
        y=g['parity']@np.array(r['histogram'])/n-g['means'][i]+H@np.asarray(r['correction'])
        F+=H.T@np.linalg.solve(R,H);z+=H.T@np.linalg.solve(R,y)
    P=np.linalg.inv(F);return P@z,(P+P.T)/2

def design(scale):
    g=geometry();x=np.floor(g['C_batches']*scale+1e-9).astype(int)
    ix=np.flatnonzero(x);led=Ledger(scale)
    assert led.can(ix,x[ix]);return ix,x[ix]

def screen(model, mean, covariance, coefficients):
    weight = nominal_coefficients()[2]
    change, upper, passed = channel_check(mean, covariance, coefficients, weight)
    target_upper = None
    if passed:
        _, _, target_upper = v2.target_screen(model, model.basis, mean, covariance,
                                              model.basis @ coefficients)
    return dict(candidate=coefficients, channel_mean=change, channel_upper=upper,
                pass_channel=passed, target_upper=target_upper,
                pass_both=bool(passed and target_upper < 0))


def main_method(ins, model, phase):
    from channel_candidate import joint_candidate

    indices, batches = design(ins.ledger.scale)
    ins.joint(np.zeros(model.dimension), indices, batches)
    mean, covariance = posterior(phase, ins.records)
    first = v2.decide(model, model.basis, mean, covariance, indices)
    correction = first.correction
    stage = 'first' if first.action == 'deploy' else 'hold'
    upper = first.target_change_upper if stage == 'first' else 0.0
    details = {}
    if stage == 'hold':
        fallback = fallback_candidate(mean, covariance)
        guard = screen(model, mean, covariance, fallback)
        details['fallback'] = guard
        if guard['pass_both']:
            stage, upper = 'fallback', guard['target_upper']
            correction = model.basis @ fallback
    details.update(provisional_stage=stage, provisional_correction=correction,
                   provisional_upper=upper, selected_candidate=stage)
    candidate, _ = joint_candidate(mean, covariance)
    if np.any(candidate[:6]):
        guard = screen(model, mean, covariance, candidate)
        if guard['pass_both'] and guard['target_upper'] < upper - 1e-12:
            correction = model.basis @ candidate
            details['selected_candidate'] = 'joint_candidate'
    return correction, details


@lru_cache(maxsize=1)
def search_settings():
    g=geometry();available=np.flatnonzero((g['depth']==2)&(g['prep']<=1)&(g['analysis']<=1))
    keep=[];outcomes=[]
    for i in available:
        psi=g['states'][g['state'][i]];v=g['vectors'][g['analysis_index'][i]]
        overlaps=abs(v.conj()@psi)**2
        if overlaps.max()>1-1e-10:keep.append(i);outcomes.append(int(overlaps.argmax()))
    keep=np.array(keep);outcomes=np.array(outcomes)
    # Public full-channel gradient response spans the six known control axes;
    # select four returning product-state templates, no hidden task outcome.
    rows=g['response'][keep,:,:6].reshape(len(keep),-1)
    _,_,p=qr(rows.T,mode='economic',pivoting=True)
    return keep[p[:4]],outcomes[p[:4]]

@lru_cache(maxsize=1)
def gsc_settings():
    g=geometry();allowed=np.flatnonzero(g['depth']==4)
    rows=g['response'][allowed,:,:6];whitened=np.linalg.solve(np.linalg.cholesky(g['covariance'][allowed]),rows)
    flat=whitened.reshape(-1,6);_,_,p=qr(flat.T,pivoting=True,mode='economic')
    chosen=list(dict.fromkeys(int(allowed[i//7]) for i in p))[:4]
    while len(chosen)<4:
        norms=np.linalg.norm(whitened,axis=(1,2));order=np.argsort(-norms)
        chosen.extend(int(allowed[i]) for i in order if int(allowed[i]) not in chosen)
        chosen=chosen[:4]
    return np.array(chosen)

def gsc(ins,model):
    g = geometry()
    ix = gsc_settings()
    response = g['response'][ix, :, :6].reshape(-1, 6)
    nominal = g['means'][ix].reshape(-1)
    correction = np.zeros(model.dimension)
    updates = []
    for batches in (6, 3):
        observed = ins.joint(correction, ix, batches).reshape(-1)
        delta = np.linalg.solve(response.T @ response + 0.1 * np.eye(6),
                                response.T @ (observed - nominal))
        correction = common.clip_correction(correction + 0.7 * (model.basis[:, :6] @ delta))
        updates.append(model.basis.T @ correction)
    return correction, {'templates': ix, 'updates': updates}

def phase_observation(model,ch,theta,seed,scene):
    from waveform_plant import probe
    vals=[];counts=[]
    for arm,coh in enumerate([model.coherence(ch,theta[-1]),model.nominal_coherence]):
        rng=np.random.default_rng(np.random.SeedSequence([seed,scene,arm,2026102202]))
        measured,raw=common.sample_coherence(coh,512,rng);vals.append(probe(measured));counts.append(raw)
    return vals[0]-vals[1],counts
