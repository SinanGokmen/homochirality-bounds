"""[numerics] 4-state ring violating Conjecture 1 (m=0, all rates positive). Deterministic, 50 digits.
m=0 <=> every edge flips c=+-1 (graph is bipartite with parts c=+1, c=-1); then
S_t = E_pi[c (h_0 - h_t)] and sup over |h_0|<=1 is E_pi|c - P*_t c|."""
import mpmath as mp
mp.mp.dps = 50
c = [1, 1, -1, -1]
def run(fwd, fast, back):
    R = {(0,2):fwd,(2,0):back,(1,2):fast,(2,1):fast,(1,3):fwd,(3,1):back,(3,0):fwd,(0,3):back}
    def gen(e):
        q = mp.zeros(4)
        for (a,b),k in R.items(): q[a,b] = mp.mpf(k)*mp.exp(e*mp.mpf(c[b]-c[a])/2)
        for a in range(4): q[a,a] = -sum(q[a,b] for b in range(4) if b != a)
        return q
    Q = gen(mp.mpf(0)); A = Q.T.copy()
    for b in range(4): A[3,b] = 1
    pi = mp.lu_solve(A, mp.matrix([0,0,0,1]))
    w = mp.matrix([[pi[i]*c[i] for i in range(4)]]); d = w - w*mp.expm(Q)
    S = sum(abs(d[0,i]) for i in range(4))
    sd = mp.sqrt(1 - sum(pi[i]*c[i] for i in range(4))**2)
    h = mp.matrix([1 if d[0,i] > 0 else -1 for i in range(4)])
    f = lambda e: (pi.T*(mp.expm(gen(e))*h))[0]
    e = mp.mpf(10)**-15
    return S, sd, (f(e)-f(-e))/(2*e)
for args in [('2.5','400','0.001'),('2.5','400','0.01'),('2.5','50','0.001')]:
    S, sd, fd = run(*args)
    print("fwd,fast,back =",args," S =",mp.nstr(S,12)," sqrtVar =",mp.nstr(sd,12)," S/sqrtVar =",mp.nstr(S/sd,10)," finite-diff S =",mp.nstr(fd,12))
