"""CCZ model interface and sampling for the reported drift family."""
from collections import OrderedDict
from types import SimpleNamespace
import numpy as np

from full_plant import CCZPlant
from env import MODEL

def physical_family_basis(m):return m.basis[:,:6].copy()
def clip_correction(c,cap=.04):
    out=np.asarray(c,float).copy();norm=np.linalg.norm(out[:-1])
    if norm>cap:out[:-1]*=cap/norm
    out[-1]=np.clip(out[-1],-.05,.05);return out
base=SimpleNamespace(PHYSICAL_CAP=.04,BOUNDARY_CAP=.05,RISK_Z=1.6448536269514722,RISK_TOLERANCE=1e-6)
def berger_basis(m,rank):
    family=physical_family_basis(m);stacked=np.vstack((m.b@family,m.a@family));_,singular,vt=np.linalg.svd(stacked,full_matrices=False)
    return family@vt[:rank].T,singular,float(np.sum(singular[:rank]**2)/np.sum(singular**2))

class Model:
    def __init__(self):
        self.plant = CCZPlant()
        self.basis = self.plant.basis.copy()
        self.dimension = self.basis.shape[0]
        self.target_unitary = self.plant.target
        with np.load(MODEL / 'public_model.npz') as response:
            self.a = response['phase_response'] @ self.basis.T
            self.b = response['open_gate_factor'] @ self.basis.T
        self.cache = OrderedDict()
        self.nominal_channel = self.unitary(np.zeros(self.dimension), 0)
        self.nominal_coherence = self.coherence(self.nominal_channel, 0)

    def unitary(self,ambient,level):
        ambient=np.asarray(ambient,float)
        key=np.round(np.r_[ambient[:252],level],15).tobytes()
        if key in self.cache:self.cache.move_to_end(key);return self.cache[key]
        channel=self.plant.channel_full(ambient,level)
        self.cache[key]=channel
        if len(self.cache)>512:self.cache.popitem(last=False)
        return channel
    def process_fidelity(self,ch,target):
        if ch.shape==(8,8):return float(abs(np.trace(target.conj().T@ch))**2/64)
        return float(np.vdot(np.kron(target.conj(),target),ch).real/64)
    def coherence(self,ch,frame):
        if ch.shape==(8,8):ch=np.kron(ch.conj(),ch)
        return self.plant.coherence(ch,frame)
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

