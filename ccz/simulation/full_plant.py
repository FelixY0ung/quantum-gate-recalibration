"""Full original pulse families with fixed known GKSL rates; no response surrogate."""
from env import *
import numpy as np
from scipy.linalg import expm
from functools import lru_cache
from fast_channel import FastPlant, propagate_real
from waveform_plant import Plant, CACHE, probe, local

def choi(ch):
    d=int(round(np.sqrt(ch.shape[0])))
    return ch.reshape(d,d,d,d).transpose(3,1,2,0).reshape(d*d,d*d)/d

def target_loss(ch, target):
    d=len(target)
    return 1-float(np.vdot(np.kron(target.conj(),target),ch).real/(d*d))

def nominal_distance(ch, nominal):
    d=int(round(np.sqrt(ch.shape[0])))
    return .5*float(np.linalg.norm(ch-nominal,'fro')**2)/(d*d)

def validity(ch):
    d=int(round(np.sqrt(ch.shape[0]))); j=choi(ch)
    return {'choi_min_eigenvalue':float(np.linalg.eigvalsh((j+j.conj().T)/2).min()),
            'tp_error':float(np.linalg.norm(np.trace(j.reshape(d,d,d,d),axis1=1,axis2=3)-np.eye(d)/d))}

class CCZPlant(FastPlant):
    def __init__(self, subdivisions=1, rate_scale=1.):
        super().__init__(subdivisions,'gauss3')
        self.rate0*=rate_scale
        cache=np.load(CACHE); self.nominal=cache['nominal_params']; self.scales=cache['parameter_scales']
        rows=self.pulses['results'];waves=self.pulses['waveforms']
        rows.sort(key=lambda x:int(x['step'])); group=[];ux=[];uy=[];dt=[]
        for k,row in enumerate(rows):
            n=int(row['total_segments']);w=np.array(waves[str(row['step'])])
            group.extend([k]*n);ux.extend(w[:n]);uy.extend(w[n:]);dt.extend([float(row['total_time'])/n]*n)
        self.group=np.array(group);self.ux=np.array(ux);self.uy=np.array(uy);self.base_dt=np.array(dt)
        self.hx=sum(local(self.x,q) for q in range(3))
        self.hy=sum(w*local(self.y,q) for q,w in enumerate([1.,.5,.2]))
        zs=[local(self.z,q) for q in range(3)]
        self.hfree=-zs[0]@zs[1]-zs[1]@zs[2]
        self.hz=sum(w*zs[q] for q,w in enumerate([1.,-.7,.4]))
        assert self.group.shape==(3960,)
    def arrays(self, ambient, level=0.):
        x=np.array(ambient[:252],float).copy()
        x[:63]*=1+level;x[126:189]+=.5*level*np.asarray(ambient[:63])
        p=self.nominal+self.scales*x;amp,du,ph,de=np.split(p,4);g=self.group
        assert np.min(du)>0
        cs=np.cos(ph[g]);sn=np.sin(ph[g])
        ax=amp[g]*(cs*self.ux-sn*self.uy);ay=amp[g]*(sn*self.ux+cs*self.uy)
        h=self.hfree+ax[:,None,None]*self.hx+ay[:,None,None]*self.hy+de[g,None,None]*self.hz
        return h,self.base_dt*du[g]
    def channel_full(self, ambient, level=0., exact=False):
        h,dt=self.arrays(ambient,level)
        if exact:
            total=np.eye(64,dtype=complex);diss=self.diss.sum(0)*(self.rate0/(.002/self.duration))
            for ht,t in zip(h,dt):
                gen=-1j*(np.kron(self.identity,ht)-np.kron(ht.T,self.identity))+diss
                total=expm(t*gen)@total
            return total
        eigen,v=np.linalg.eigh(h)
        phase=np.exp(-1j*eigen[:,None,:]*dt[:,None,None]/self.subdivisions*self.coefficients[None,:,None])
        unitaries=np.einsum('mij,msj,mkj->msik',v,phase,v.conj(),optimize=True)
        real=propagate_real(np.ascontiguousarray(unitaries),dt,self.rate0,self.subdivisions,self.before,self.after,self.pairs)
        return self.real_basis@real@self.real_basis.conj().T
    def score(self,ch): return target_loss(ch,self.target),validity(ch)

