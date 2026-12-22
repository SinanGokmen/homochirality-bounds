"""Checks of DrivenMemory.lean: (A) random driven, non-stationary, multi-channel networks, slope by finite
differences of the full nonlinear dynamics; (B) N independent driven molecules: gauged m versus naive m."""
import itertools, math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
rng = np.random.default_rng(3); out = []
def say(s): print(s, flush=True); out.append(s)
def ep(F):
    e = F > 0; return .5*np.sum((F-F.swapaxes(-1,-2))[e]*np.log(F[e]/F.swapaxes(-1,-2)[e]))
worst = -9; idmax = 0
for trial in range(60):
    n, R = rng.integers(3, 6), rng.integers(1, 4); amp = rng.uniform(.3, 3)
    A, B, ph = rng.normal(0, amp, (R, n, n)), rng.normal(0, amp, (R, n, n)), rng.uniform(0, 6, (R, n, n))
    off = 1 - np.eye(n); c = rng.choice([-1., 0, 1], n) if trial % 2 else rng.normal(size=n)
    b = rng.uniform(-1, 1, R); T = math.exp(rng.uniform(-2, 1.5)); k = 0.; p0 = rng.dirichlet(np.ones(n)*.5) if trial % 3 else np.eye(n)[0]*.999+.001/n
    q = lambda s, e=0.: np.exp(A + B*np.sin(s+ph) + e*(c[None,:]-c[:,None])/2)*off
    def L(s, e=0.): Q = q(s, e).sum(0); return Q - np.diag(Q.sum(1))
    prop = lambda e: solve_ivp(lambda s, y: (y.reshape(n, n) @ L(s, e)).ravel(), (0, T), np.eye(n).ravel(), rtol=1e-10, atol=1e-12, method="LSODA").y[:, -1].reshape(n, n)
    d = 1e-4; dp = p0 @ (prop(d) - prop(-d))/(2*d); S = np.abs(dp).sum()      # sup over readouts
    def aux(s, y):
        p = y[:n]; F = p[:, None]*q(s); ch = F.sum(1) - F.sum(2)
        return np.r_[p @ L(s), ep(F), (np.abs(ch)*np.abs(c[None]-b[:, None])).sum()]
    y = solve_ivp(aux, (0, T), np.r_[p0, 0, 0], rtol=1e-9, atol=1e-11, method="LSODA").y[:, -1]
    m = max(np.abs((c[:,None]+c[None])/2 - x)[off > 0].max() for x in b)
    rhs = y[:n] @ abs(c-k) + p0 @ abs(c-k) + y[n+1] + m*math.sqrt(y[n]/2); worst = max(worst, S/rhs)
say(f"[numerics] A. 60 driven multi-channel networks: max S/bound = {worst:.4f} (must be <= 1)")
say("[numerics] B. N independent driven three-state molecules (A,L,D), collective c = #L-#D, readout sup")
K1 = np.array([[0, 3, .5], [.5, 0, 3], [3, .5, 0]]); c1 = np.array([0., 1, -1])
for N in range(1, 6):
    st = list(itertools.product(range(3), repeat=N)); ix = {s: i for i, s in enumerate(st)}; M = len(st); K = np.zeros((M, M))
    for s in st:
        for i in range(N):
            for y in range(3):
                if y != s[i]: K[ix[s], ix[s[:i]+(y,)+s[i+1:]]] = K1[s[i], y]
    c = np.array([sum(c1[a] for a in s) for s in st]); pi = np.ones(M)/M; gen = lambda K: K - np.diag(K.sum(1))
    s1 = ep(pi[:, None]*K); V = pi @ c**2; t = .6
    A = np.zeros((M+1, M+1)); A[0, 1:] = pi @ gen(K*(c[None]-c[:, None])/2); A[1:, 1:] = gen(K)
    S = np.abs(expm(A*t)[0, 1:]).sum(); g = .5*math.sqrt(s1*t/2); nm = np.abs((c[:,None]+c[None])/2)[K > 0].max()
    say(f"   N={N}: S={S:.4f}  2sqrtVar={2*math.sqrt(V):.3f}  memory term: gauged m=0.5 -> {g:.3f}, naive m={nm:.1f} -> {nm*math.sqrt(s1*t/2):.3f}")
    assert S <= 2*math.sqrt(V) + g
from pathlib import Path; (Path(__file__).parent/"check_driven.log").write_text("\n".join(out)+"\n"); assert worst <= 1
