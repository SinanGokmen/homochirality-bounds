"""Kondepudi-Nelson passage: where is the evidence stored and what does the bound charge for it?

Along the racemic branch the collective chirality c = #L-#D is a driven birth-death chain: making L is c -> c+1,
making D is c -> c-1. PV multiplies these rates by e^{+-eps/2}: exactly an energy perturbation along c, with midpoints c+-1/2.
Gaussian regime: v = Var c obeys v' = 2 r v + R, r = B gamma t; d<c>/deps = u obeys u' = r u + R/2.
[thermal noise only, rho = 1; per-event bias eps/2 as in the vertex convention]
Terms of weighted_memory_bound (k = b = 0):
  S = sqrt(2/pi) u/sqrt v ; store = E|c_t| + E|c_0| ; Rel = int 1.138 |v'|/(2 sqrt v) ; M = sqrt(1/2 int 3 v'^2/(2R)) ;
  Sigma_c = int v'^2/(2 R v)  (entropy production of the c chain)."""
import math, json, numpy as np
from pathlib import Path
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
out=[]; res={}
def say(s): print(s); out.append(s)
A1=math.sqrt(2/math.pi); g=lambda z: abs(z*(1-z*z))*math.exp(-z*z/2)/math.sqrt(2*math.pi)
from scipy.integrate import quad
KR=2*(quad(g,0,1)[0]+quad(g,1,20)[0])
def passage(r,R,t0,t1,v0,c_out):
    f=lambda t,y: [2*r(t)*y[0]+R(t), r(t)*y[1]+R(t)/2, KR*abs(2*r(t)*y[0]+R(t))/(2*math.sqrt(y[0])), .75*(2*r(t)*y[0]+R(t))**2/R(t), (2*r(t)*y[0]+R(t))**2/(2*R(t)*y[0])]
    y=solve_ivp(f,(t0,t1),[v0,-R(t0)/(2*r(t0)),0,0,0],rtol=1e-10,atol=1e-14*np.array([v0,v0,math.sqrt(v0),v0,1]),t_eval=c_out,method="LSODA").y
    v,u=y[0],y[1]; return dict(S=A1*u/np.sqrt(v),store=A1*(np.sqrt(v)+math.sqrt(v0)),rel=y[2],M=np.sqrt(y[3]),Sig=y[4],v=v)
say("[numerics] 1. universal passage, tau = sqrt(B gamma) t, unit sqrt(R/sqrt(B gamma)); start tau=-8")
taus=np.array([-1,0,.5,1,1.5,2]); p=passage(lambda t:t,lambda t:1.,-8,2,1/16,taus)
say("    tau      S     E|c|   Rel     M    bound   S/E|c|  Sigma_c/k_B")
for i,t in enumerate(taus):
    b=p['store'][i]+p['rel'][i]+p['M'][i]; assert p['S'][i]<=b
    say(f"  {t:5.1f} {p['S'][i]:7.4f} {A1*math.sqrt(p['v'][i]):7.4f} {p['rel'][i]:6.3f} {p['M'][i]:6.3f} {b:7.3f} {p['S'][i]/(A1*math.sqrt(p['v'][i])):7.3f} {p['Sig'][i]:9.3f}")
res["universal"]={k:v.tolist() for k,v in p.items()}|{"tau":taus.tolist()}
say(f"    exact at tau=0: S/E|c| = u/v = 1/sqrt2 = {1/math.sqrt(2):.4f}")
# ---- KN 1985 parameters
k1,k2,k3,km1,km2=5e-5,2.5e-5,1e-3,2.5e-10,1.25e-10; NA=6.02214e23; V=4e9; YR=3.156e7
X=lambda l:((k2*l-km1)+math.sqrt((k2*l-km1)**2+4*(km2+k3)*k1*l))/(2*(km2+k3)); rr=lambda l:k2*l-km1-2*km2*X(l)
lc=brentq(rr,1e-7,1e-3); d=json.load(open(Path(__file__).parents[1]/"results/reanalysis.json"))["KN"]
gam=4*math.pi/(k2*d["window_s"]**2); Rl=lambda l:2*(k1+k2*X(l))*l*V*NA; tu=1/math.sqrt(k2*gam)
R0=Rl(lc); q=passage(lambda t:t,lambda t:Rl(lc+gam*t*tu)/R0 if lc+gam*t*tu>0 else 1e-9,-3,0,1/6,np.array([0.]))
sc=math.sqrt(R0*tu); aff=math.log(k1*lc/(km1*X(lc))); nX=2*X(lc)*V*NA
say(f"[numerics] 2. KN 1985: lambda_c={lc:.4e}, gamma={gam:.3e} M^2/s, window {d['window_s']/YR:.0f} yr, R={R0:.3e}/s, unit={sc:.3e}")
s0,crms=float(q['S'][0])*sc,math.sqrt(q['v'][0])*sc; ev=R0*d["window_s"]
say(f"    at criticality: S={s0:.3e}, c_rms={crms:.3e} molecules out of {nX:.2e}: enantiomeric excess {crms/nX:.1e}; sqrt(N_X)={math.sqrt(nX):.2e}")
say(f"    entropy of the c chain: {q['Sig'][0]:.3f} k_B;  real chemistry: affinity {aff:.2f} kT per production step x {ev:.2e} events = {aff*ev:.2e} k_B (annihilation not counted)")
say(f"    single-molecule price 2 S^2/m^2 (m=1) would be {2*s0*s0:.2e} k_B: it does NOT apply to evidence stored in collective c")
res["KN"]=dict(S=s0,crms=crms,nX=nX,Sig_c=float(q['Sig'][0]),affinity=aff,Sig_real=aff*ev)
# ---- exact driven birth-death chain
say("[numerics] 3. exact driven chain on c=-200..200, r=B g t realised by rates R/2 (1 +- 2 r c/R)^+-: check of every term")
C=np.arange(-200,201); n=len(C)
def chain(Rb,bg,tf):
    t0=-4/math.sqrt(bg); up=lambda t:np.maximum(Rb/2+bg*t*C/2,1e-3)*(C<200); dn=lambda t:np.maximum(Rb/2-bg*t*C/2,1e-3)*(C>-200)
    p=np.exp(-C**2*(-bg*t0)/Rb); p/=p.sum()
    def f(t,y):
        p,q=y[:n],y[n:2*n]; U,D=up(t),dn(t)
        def flow(a,b): z=np.zeros(n); z-=a; z[1:]+=a[:-1]; z-=b; z[:-1]+=b[1:]; return z
        dp=flow(U*p,D*p); dq=flow(U*q,D*q)+flow(U*p/2,-D*p/2); a,b=(U*p)[:-1],(D*p)[1:]
        ok=(a>1e-250)&(b>1e-250); s=np.zeros(n-1); s[ok]=(a[ok]-b[ok])*np.log(a[ok]/b[ok]); mid=C[:-1]+.5
        return np.r_[dp,dq,(np.abs(dp)*np.abs(C)).sum(),(mid**2*s).sum(),s.sum()]
    y=solve_ivp(f,(t0,tf/math.sqrt(bg)),np.r_[p,np.zeros(n),0,0,0],method="LSODA",rtol=1e-8,atol=1e-12,lband=None).y[:,-1]
    P,Q=y[:n],y[n:2*n]; S=np.abs(Q).sum(); st=(P+p)@np.abs(C); return S,P@np.abs(C),st,y[2*n],math.sqrt(y[2*n+1]/2),y[2*n+2]
for Rb,bg,tf in ((20,.01,0),(20,.01,.7),(60,.03,0)):
    S,E,st,rel,M,sg=chain(Rb,bg,tf); b=st+rel+M; assert S<=b
    say(f"    R={Rb} Bg={bg} tau={tf}: S={S:.3f} E|c|={E:.3f} S/E|c|={S/E:.3f} Rel={rel:.2f} M={M:.2f} bound={b:.2f} Sigma_c={sg:.3f}")
(Path(__file__).parent/"kn_dissipation.log").write_text("\n".join(out)+"\n"); (Path(__file__).parent/"kn_dissipation.json").write_text(json.dumps(res,indent=1,default=float))
