"""Shared finite-library instrument; no hidden truth exposed to controllers."""
from env import *
import numpy as np
from dataclasses import dataclass,field
from scipy.linalg import qr
from numba import njit
from functools import lru_cache
import common
import kernel_control_v2 as v2
import kernel_control as v1
from fast_channel import rotate,noise
from full_plant import target_loss
CHUNK=10000
G=None
def geometry():
    global G
    if G is None:G=dict(np.load(LIMITED/'geometry.npz'))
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

def posterior(phase,records,scale=1.,use_phase=True):
    g=geometry();F=np.linalg.inv(g['prior']);z=np.zeros(7)
    if use_phase:F+=g['A'].T@np.linalg.solve(g['Rphase'],g['A']);z+=g['A'].T@np.linalg.solve(g['Rphase'],phase)
    for r in records:
        i=r['index'];n=r['batches']*CHUNK;H=g['response'][i];R=g['covariance'][i]/n
        y=g['parity']@np.array(r['histogram'])/n-g['means'][i]+H@np.asarray(r['correction'])
        F+=H.T@np.linalg.solve(R,H);z+=H.T@np.linalg.solve(R,y)
    P=np.linalg.inv(F);return P@z,(P+P.T)/2

def design(arm,scale):
    g=geometry();x=np.floor(g[arm+'_batches']*scale+1e-9).astype(int)
    ix=np.flatnonzero(x);led=Ledger(scale)
    assert led.can(ix,x[ix]);return ix,x[ix]

def main_method(ins,model,phase,arm='C'):
    ix,bs=design(arm,ins.ledger.scale);ins.joint(np.zeros(model.dimension),ix,bs)
    mean,P=posterior(phase,ins.records)
    d=v2.decide(model,model.basis,mean,P,ix)
    return d.correction,{'mean':mean,'covariance':P,'candidate':model.basis.T@d.candidate,'action':d.action,
        'target_upper':d.target_change_upper,'target_mean':d.target_change_mean,'target_sd':d.target_change_sd,'quadratic_upper':d.quadratic_risk_upper}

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
    g=geometry();allowed=np.flatnonzero(g['depth']==1)
    rows=g['response'][allowed,:,:6];whitened=np.linalg.solve(np.linalg.cholesky(g['covariance'][allowed]),rows)
    flat=whitened.reshape(-1,6);_,_,p=qr(flat.T,pivoting=True,mode='economic')
    chosen=list(dict.fromkeys(int(allowed[i//7]) for i in p))[:4]
    while len(chosen)<4:
        norms=np.linalg.norm(whitened,axis=(1,2));order=np.argsort(-norms)
        chosen.extend(int(allowed[i]) for i in order if int(allowed[i]) not in chosen)
        chosen=chosen[:4]
    return np.array(chosen)

def gsc(ins,model):
    g=geometry();ix=gsc_settings();correction=np.zeros(model.dimension);H=g['response'][ix,:,:6].reshape(-1,6)
    count=0;batch=max(1,min(6,int(6*ins.ledger.scale)))
    for _ in range(4):
        if not ins.ledger.can(ix,batch):break
        y=ins.joint(correction,ix,batch).reshape(-1)-g['means'][ix].reshape(-1)
        delta=np.linalg.solve(H.T@H+.1*np.eye(6),H.T@y)
        correction=common.clip_correction(correction+.7*(model.basis[:,:6]@delta));count+=1
    return correction,{'action':'deploy' if count else 'budget_stop','iterations':count,'templates':ix,'rank':int(np.linalg.matrix_rank(H))}

@lru_cache(maxsize=4)
def bayes_schedule(scale):
    # Covariance-only adaptive choices are data-independent in this fixed
    # linear Gaussian model; caching the schedule preserves the algorithm.
    g=geometry();P=np.linalg.inv(g['F0']);W=g['W'];led=Ledger(scale);schedule=[]
    costs=np.vstack([np.ones(len(g['depth'])),g['depth'],g['prep'],g['analysis']])*CHUNK
    while len(schedule)<144:
        mask=np.all(costs<=(led.caps()-led.usage)[:,None]+1e-6,axis=0)
        if len(led.per_setting)>=8:
            support=np.zeros(len(mask),bool);support[list(led.per_setting)]=True;mask&=support
        for i,n in led.per_setting.items():
            if n+CHUNK>240000*scale:mask[i]=False
        active=np.flatnonzero(mask)
        if not len(active):break
        future=np.linalg.inv(np.linalg.inv(P)[None]+CHUNK*g['fisher'][active])
        gain=np.trace(W@P)-np.einsum('ij,nji->n',W,future)
        charge=(np.vstack([np.ones(len(active)),g['depth'][active],g['prep'][active],g['analysis'][active]])/np.array([72,144,144,72])[:,None]).sum(0)
        i=int(active[np.argmax(gain/charge)])
        led.add([i],1);schedule.append(i);P=np.linalg.inv(np.linalg.inv(P)+CHUNK*g['fisher'][i])
        if np.trace(W@P)<=1e-10:break
    return tuple(schedule)

def bayes(ins,model,phase):
    g=geometry();schedule=bayes_schedule(ins.ledger.scale)
    for i in schedule:ins.joint(np.zeros(model.dimension),[i],1)
    mean,P=posterior(phase,ins.records)
    return common.clip_correction(model.basis@mean),{'action':'deploy' if schedule else 'budget_stop','rounds':len(schedule),'mean':mean,'covariance':P,'gate_variance':np.trace(g['W']@P)}

def phase_observation(model,ch,theta,seed,scene):
    from waveform_plant import probe
    vals=[];counts=[]
    for arm,coh in enumerate([model.coherence(ch,theta[-1]),model.nominal_coherence]):
        rng=np.random.default_rng(np.random.SeedSequence([seed,scene,arm,2026102202]))
        measured,raw=common.sample_coherence(coh,512,rng);vals.append(probe(measured));counts.append(raw)
    return vals[0]-vals[1],counts
