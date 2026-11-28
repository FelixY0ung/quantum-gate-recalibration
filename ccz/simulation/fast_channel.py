"""Numerical kernels for open CCZ waveform propagation.
The main comparison chooses the positive Gauss-3 splitting in full_plant.CCZPlant.
"""
import os,sys
sys.dont_write_bytecode=True
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS'):os.environ[key]='1'
from pathlib import Path
import time,json
import numpy as np
from numba import njit
from waveform_plant import Plant
HERE=Path(__file__).resolve().parent

@njit(cache=False)
def noise(C,duration,rate):
    # Output row is a + 8*b (column-major). Independent amplitude damping and
    # dephasing commute locally; update each qubit block without a dense matrix.
    attenuation=np.exp(-rate*duration);coherence=np.exp(-1.5*rate*duration)
    for mask in (4,2,1):
        for a in range(8):
            for b in range(8):
                if (a&mask)==0 and (b&mask)==0:
                    r0=a+8*b;r1=(a+mask)+8*(b+mask)
                    for col in range(C.shape[1]):
                        C[r0,col]+=(1-attenuation)*C[r1,col]
                        C[r1,col]*=attenuation
                elif ((a&mask)==0)!=((b&mask)==0):
                    row=a+8*b
                    for col in range(C.shape[1]):C[row,col]*=coherence
    return C

@njit(cache=False)
def rotate(C,U):
    # rho[a,b,col] -> U rho U^dagger, two 8x8 by 8x(8*k) products.
    k=C.shape[1]
    left=np.empty((8,8*k),dtype=np.complex128)
    for a in range(8):
        for b in range(8):
            for col in range(k):left[a,b*k+col]=C[a+8*b,col]
    left=U@left
    right=np.empty((8,8*k),dtype=np.complex128)
    for b in range(8):
        for a in range(8):
            for col in range(k):right[b,a*k+col]=left[a,b*k+col]
    right=U.conj()@right
    for a in range(8):
        for b in range(8):
            for col in range(k):C[a+8*b,col]=right[b,a*k+col]
    return C

@njit(cache=False)
def propagate(unitaries,durations,rate,subdivisions,coefficients):
    channel=np.eye(64,dtype=np.complex128)
    for j in range(len(durations)):
        dt=durations[j]/subdivisions
        for rep in range(subdivisions):
            for stage in range(len(coefficients)):
                channel=noise(channel,dt*coefficients[stage]/2,rate)
                channel=rotate(channel,unitaries[j,stage])
                channel=noise(channel,dt*coefficients[stage]/2,rate)
    return channel

class FastPlant(Plant):
    def __init__(self,subdivisions=1,order=4):
        super().__init__();self.subdivisions=subdivisions
        a=1/(2-2**(1/3))
        self.coefficients=np.array([a,1-2*a,a]) if order==4 else np.array([1.])
        if order=='suzuki5':
            a=1/(4-4**(1/3));self.coefficients=np.array([a,a,1-4*a,a,a])
        self.before=self.coefficients/2;self.after=self.coefficients/2
        if order=='gauss3':
            t=np.array([.5-np.sqrt(15)/10,.5,.5+np.sqrt(15)/10])
            self.coefficients=np.diff(np.r_[0,t,1]);self.before=np.r_[0,5/18,4/9,5/18];self.after=np.zeros(4)
        self.pairs=np.array([(a,b) for a in range(8) for b in range(a+1,8)],dtype=np.int64)
        basis=np.zeros((64,64),complex)
        for a in range(8):basis[a+8*a,a]=1
        for k,(a,b) in enumerate(self.pairs):
            basis[a+8*b,8+k]=1/np.sqrt(2);basis[b+8*a,8+k]=1/np.sqrt(2)
            basis[a+8*b,36+k]=1j/np.sqrt(2);basis[b+8*a,36+k]=-1j/np.sqrt(2)
        self.real_basis=basis
    def fast_channel(self,theta):
        h=self.h0+np.einsum('k,mkij->mij',theta[:6],self.dh)
        eigen,v=np.linalg.eigh(h)
        phase=np.exp(-1j*eigen[:,None,:]*self.dt[:,None,None]/self.subdivisions*self.coefficients[None,:,None])
        unitary=np.einsum('mij,msj,mkj->msik',v,phase,v.conj(),optimize=True)
        real=propagate_real(np.ascontiguousarray(unitary),self.dt,self.rate0,self.subdivisions,self.before,self.after,self.pairs)
        return self.real_basis@real@self.real_basis.conj().T

@njit(cache=False)
def real_rotation(U,pairs):
    T=np.empty((64,64),dtype=np.float64);root=np.sqrt(2.)
    for a in range(8):
        for k in range(8):T[a,k]=(U[a,k]*U[a,k].conjugate()).real
        for j in range(28):
            k,l=pairs[j];v=U[a,k]*U[a,l].conjugate()
            T[a,8+j]=root*v.real;T[a,36+j]=-root*v.imag
    for i in range(28):
        a,b=pairs[i]
        for k in range(8):
            v=U[a,k]*U[b,k].conjugate();T[8+i,k]=root*v.real;T[36+i,k]=root*v.imag
        for j in range(28):
            k,l=pairs[j];v1=U[a,k]*U[b,l].conjugate();v2=U[a,l]*U[b,k].conjugate()
            T[8+i,8+j]=(v1+v2).real;T[36+i,8+j]=(v1+v2).imag
            T[8+i,36+j]=-(v1-v2).imag;T[36+i,36+j]=(v1-v2).real
    return T

@njit(cache=False)
def real_noise(C,duration,rate,pairs,lookup):
    e=np.exp(-rate*duration);v=np.exp(-1.5*rate*duration)
    for mask in (4,2,1):
        for a in range(8):
            if (a&mask)==0:
                for col in range(64):C[a,col]+=(1-e)*C[a+mask,col];C[a+mask,col]*=e
        for i in range(28):
            a,b=pairs[i]
            if (a&mask)==0 and (b&mask)==0:
                j=lookup[a+mask,b+mask]
                for col in range(64):
                    C[8+i,col]+=(1-e)*C[8+j,col];C[8+j,col]*=e
                    C[36+i,col]+=(1-e)*C[36+j,col];C[36+j,col]*=e
            elif ((a&mask)==0)!=((b&mask)==0):
                for col in range(64):C[8+i,col]*=v;C[36+i,col]*=v
    return C

@njit(cache=False)
def propagate_real(unitaries,durations,rate,subdivisions,before,after,pairs):
    C=np.eye(64);lookup=np.zeros((8,8),np.int64)
    for i in range(28):a,b=pairs[i];lookup[a,b]=i
    for j in range(len(durations)):
        dt=durations[j]/subdivisions
        for rep in range(subdivisions):
            for stage in range(len(before)):
                if before[stage]!=0:C=real_noise(C,dt*before[stage],rate,pairs,lookup)
                C=real_rotation(unitaries[j,stage],pairs)@C
                if after[stage]!=0:C=real_noise(C,dt*after[stage],rate,pairs,lookup)
    return C

