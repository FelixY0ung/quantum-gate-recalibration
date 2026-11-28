"""Independent column-major GKSL plant from frozen waveform arrays.
No imports from previous research scripts; no old files are written.
"""
import os,sys
sys.dont_write_bytecode=True
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[name]='1'
from pathlib import Path
import json,hashlib
import numpy as np
from scipy.linalg import expm
from env import MODEL
CACHE=MODEL/"pulse_template.npz"
def read(p):return json.loads(Path(p).read_text(encoding='utf-8'))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def kron(ops):
    out=np.array([[1.]],complex)
    for op in ops:out=np.kron(out,op)
    return out
def local(op,q):return kron([op if j==q else np.eye(2) for j in range(3)])
class Plant:
    def __init__(self):
        self.pulses=read(MODEL/'pulses.json')
        cache=np.load(CACHE);self.target=cache['target'];self.basis=np.array(read(MODEL/'basis.json'))
        self.scales=cache['parameter_scales'];self.nominal=cache['nominal_params']
        assert self.basis.shape==(253,7)
        assert np.max(abs(self.basis[63:189,:6]))==0
        self.x=np.array([[0,1],[1,0]],complex);self.y=np.array([[0,-1j],[1j,0]],complex);self.z=np.diag([1.,-1.])
        zs=[local(self.z,q) for q in range(3)];self.xt=local(self.x,2);self.yt=local(self.y,2)
        h0=-zs[0]@zs[1]-zs[1]@zs[2];hx=sum(local(self.x,q) for q in range(3))
        hy=sum(w*local(self.y,q) for q,w in enumerate([1.,.5,.2]));hz=sum(w*zs[q] for q,w in enumerate([1.,-.7,.4]))
        amp,du,ph,de=np.split(self.nominal,4);rows=[];waves={}
        rows=self.pulses['results'];waves=self.pulses['waveforms']
        rows.sort(key=lambda x:int(x['step']));assert len(rows)==63
        hs=[];times=[];dh=[]
        for i,row in enumerate(rows):
            n=int(row['total_segments']);dt=float(row['total_time'])/n*du[i]
            wave=np.array(waves[str(row['step'])]);cs=np.cos(ph[i]);sn=np.sin(ph[i])
            for ux,uy in zip(wave[:n],wave[n:]):
                drive=(cs*ux-sn*uy)*hx+(sn*ux+cs*uy)*hy
                hs.append(h0+amp[i]*drive+de[i]*hz);times.append(dt)
                dh.append(np.array([self.scales[i]*self.basis[i,k]*drive+self.scales[189+i]*self.basis[189+i,k]*hz for k in range(6)]))
        self.h0=np.array(hs);self.dh=np.array(dh);self.dt=np.array(times);self.duration=float(self.dt.sum())
        assert len(self.dt)==3960
        self.rate0=.002/self.duration;identity=np.eye(8);lower=np.array([[0,1],[0,0]],complex)
        dissip=[]
        for op0,weight in [(lower,1.),(self.z,.5)]:
            full=np.zeros((64,64),complex)
            for q in range(3):
                op=local(op0,q);k=op.conj().T@op
                full+=weight*(np.kron(op.conj(),op)-.5*np.kron(identity,k)-.5*np.kron(k.T,identity))
            dissip.append(self.rate0*full)
        self.diss=np.array(dissip);self.identity=identity
        self.vtarget=self.target.reshape(-1,order='F')/np.sqrt(8)
    def channel(self,theta):
        h=self.h0+np.einsum('k,mkij->mij',theta[:6],self.dh)
        diss=np.einsum('a,aij->ij',np.exp(theta[7:9]),self.diss)
        total=np.eye(64,dtype=complex)
        for ht,dt in zip(h,self.dt):
            gen=-1j*(np.kron(self.identity,ht)-np.kron(ht.T,self.identity))+diss
            total=expm(dt*gen)@total
        return total
    def choi(self,ch):
        j=np.empty((64,64),complex)
        for a in range(8):
            for b in range(8):
                e=np.zeros((8,8),complex);e[a,b]=1
                j[a*8:(a+1)*8,b*8:(b+1)*8]=(ch@e.reshape(-1,order='F')).reshape(8,8,order='F')/8
        return j
    def score(self,ch):
        j=self.choi(ch);loss=1-float(np.vdot(self.vtarget,j@self.vtarget).real)
        return loss,{'choi_min_eigenvalue':float(np.linalg.eigvalsh((j+j.conj().T)/2).min()),
          'tp_error':float(np.linalg.norm(np.trace(j.reshape(8,8,8,8),axis1=1,axis2=3)-np.eye(8)/8))}
    def coherence(self,ch,frame):
        states=np.zeros((2,8),complex);states[0,:2]=1/np.sqrt(2);states[1,6:]=1/np.sqrt(2)
        rho=np.einsum('si,sj->sij',states,states.conj());out=[]
        angle=np.zeros(8);angle[6]=frame*.05/2;angle[7]=-frame*.05/2
        frame_u=np.diag(np.exp(-1j*angle))
        for n in range(1,9):
            rho=(ch@rho.transpose(0,2,1).reshape(2,64).T).T.reshape(2,8,8).transpose(0,2,1)
            if n in (1,2,4,8):
                rr=frame_u@rho@frame_u.conj().T
                out.append(np.einsum('sij,ji->s',rr,self.xt)+1j*np.einsum('sij,ji->s',rr,self.yt))
        return np.array(out)
def probe(coh):
    dep=np.array([1,2,4,8]);values=np.angle(coh[:,1]*coh[:,0].conj()*np.exp(-1j*np.pi*dep))
    weight=np.maximum(np.sqrt(abs(coh[:,0])*abs(coh[:,1])),.05)**2
    design=np.column_stack([np.ones(4),dep]);return np.linalg.lstsq(design*np.sqrt(weight)[:,None],values*np.sqrt(weight),rcond=None)[0]
