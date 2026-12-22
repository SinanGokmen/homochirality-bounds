"""Finite-bias bound on random driven networks, full nonlinear dynamics, eps up to 3."""
import math, numpy as np
from scipy.integrate import solve_ivp
from pathlib import Path
rng=np.random.default_rng(11); worst=0
def ep(F):
    e=F>0; return .5*np.sum((F-F.swapaxes(-1,-2))[e]*np.log(F[e]/F.swapaxes(-1,-2)[e]))
for tr in range(40):
    n,R=rng.integers(2,6),rng.integers(1,3); A,B,ph=(rng.normal(0,2,(R,n,n)) for _ in range(3)); off=1-np.eye(n)
    c=rng.choice([-1.,0,1],n); b=rng.uniform(-1,1,R); T=math.exp(rng.uniform(-1,1.5)); eps=rng.uniform(.3,3); p0=rng.dirichlet(np.ones(n))
    dc=(c[None]-c[:,None])/2; m=max(np.abs((c[:,None]+c[None])/2-x)[off>0].max() for x in b); Bd=Sg=0; P=[]
    for e in np.linspace(0,eps,9):
        def rhs(s,y):
            p=y[:n]; F=p[:,None]*np.exp(A+B*np.sin(s+ph)+e*dc)*off; ch=F.sum(1)-F.sum(2)
            return np.r_[ch.sum(0),ep(F),(np.abs(ch)*np.abs(c[None]-b[:,None])).sum()]
        y=solve_ivp(rhs,(0,T),np.r_[p0,0,0],rtol=1e-8,atol=1e-10,method="LSODA").y[:,-1]
        Bd=max(Bd,y[:n]@abs(c)+p0@abs(c)+y[n+1]); Sg=max(Sg,y[n]); P.append(y[:n])
    worst=max(worst,np.abs(P[-1]-P[0]).sum()/(eps*(Bd+m*math.sqrt(Sg/2)))) if np.ptp(c) else worst
s=f"[numerics] 40 driven networks, eps in [0.3,3]: max |G(eps)-G(0)|/bound = {worst:.4f} (sup of the bound sampled at 9 biases)"
print(s); assert worst<=1; (Path(__file__).parent/"check_finite.log").write_text(s+"\n")
