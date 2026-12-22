"""Threshold memory saturates m sqrt(Sigma/2). Walk i=-L..L; step i -> A_i -> i+1 through an intermediate of
c=+1 and i+1 -> B_i -> i through c=-1; every edge has affinity alpha along that cycle, intermediates have
weight eta. The two last steps are latched with affinity Lam. Start i=0, read w=sign at the ends.
S and Sigma are exact t->infinity values up to the slow leak exp(-Lam): solved with the ends absorbing,
plus the latch entropy (each run latches once, at most Lam+O(1))."""
import math, numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import spsolve
from pathlib import Path
out=[]
def run(L, al, eta=1e-6, Lam=30.):
    n=2*L+1; N=n+2*(n-1); c=np.zeros(N); E=[]
    f,g=math.exp(al/2),math.exp(-al/2)
    for i in range(n-1):
        A,B=n+2*i,n+2*i+1; c[A],c[B]=1,-1
        E+=[(i,A),(A,i+1),(i+1,B),(B,i)]           # direction of the current
    q=lil_matrix((N,N)); dq=lil_matrix((N,N))
    for x,y in E:
        for a,b,r in ((x,y,f),(y,x,g)):
            r=r/(eta if a>=n else 1); q[a,b]+=r; dq[a,b]+=r*(c[b]-c[a])/2
    for e in (0,n-1):
        q[e,:]=0; dq[e,:]=0                          # latched ends
    q=q.tocsr(); dq=dq.tocsr(); I=np.array([x for x in range(N) if x not in (0,n-1)])
    G=q-__import__("scipy.sparse",fromlist=["x"]).diags(np.asarray(q.sum(1)).ravel())
    w=np.zeros(N); w[0],w[n-1]=-1,1
    M=G[I][:,I].tocsc(); h=w.copy(); h[I]=spsolve(M,-(G[I]@w))
    rhs=dq@h-np.asarray(dq.sum(1)).ravel()*h; u=np.zeros(N); u[I]=spsolve(M,-rhs[I])
    e0=np.zeros(N); e0[L]=1; occ=spsolve(M.T.tocsc(),-e0[I]); T=np.zeros(N); T[I]=occ   # expected times
    # entropy: path-wise medium entropy al*(net current) + system entropy change (<= ln 2 + O(eta))
    Sm=sum(al*(T[x]*q[x,y]-T[y]*q[y,x]) for x,y in E if x not in (0,n-1) and y not in (0,n-1))
    Sg=Sm+Lam+math.log(2); return u[L],Sg,.5*math.sqrt(Sg/2)
for L,al in ((20,1.),(50,.7),(100,.5),(200,.4),(400,.3),(800,.2)):
    S,Sg,b=run(L,al); s=f"[numerics] L={L:4d} alpha={al:.2f}: S={S:9.3f}  Sigma={Sg:11.2f}  m sqrt(Sigma/2)={b:9.3f}  ratio={S/b:.4f}"; print(s); out.append(s)
(Path(__file__).parent/"saturation.log").write_text("\n".join(out)+"\n")
