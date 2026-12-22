"""Falsification of Conjecture 1:  |S_t| <= sqrt(Var c) + m sqrt(Sigma_t/2).
Self-contained (numpy, scipy). Deterministic. Writes falsify_conj1.{log,json} next to this file.

S_t   = sup_{|w|<=1} d/de E_pi[w(X_t)],  k_xy(e) = k_xy exp(e (c_y-c_x)/2), start at stationary pi
Sigma = t * sum_edges (F_xy-F_yx) ln(F_xy/F_yx),  m = max_edges |(c_x+c_y)/2 - E_pi c|
R     = (S_t - sqrt Var)/(m sqrt(Sigma_t/2))          (+inf if m = 0 and the numerator is > 0)
C     = (S_t - 2 sqrt Var)/(m sqrt(Sigma_t/2))        corrected bound says C <= 1
"""
import json, math, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.optimize import differential_evolution, minimize

OUT = Path(__file__).resolve().parent
LOG = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); LOG.append(s)

def gen(K):
    L = np.array(K, float); np.fill_diagonal(L, 0); np.fill_diagonal(L, -L.sum(1)); return L

def stat(L):
    # GTH elimination: no subtractions, accurate for extreme rates
    A = L.copy(); n = len(A); np.fill_diagonal(A, 0)
    for k in range(n - 1, 0, -1):
        A[:k, k] /= A[k, :k].sum(); A[:k, :k] += np.outer(A[:k, k], A[k, :k])
    p = np.ones(n)
    for k in range(1, n): p[k] = p[:k] @ A[:k, k]
    return p / p.sum()

def setup(K, c):
    L = gen(K); pi = stat(L); F = pi[:, None] * K; np.fill_diagonal(F, 0)
    cb = pi @ c; V = pi @ (c - cb) ** 2
    e = F > 0
    sig = .5 * ((F - F.T)[e] * np.log(F[e] / F.T[e])).sum()
    m = np.abs((c[:, None] + c[None]) / 2 - cb)[e].max()
    dL = gen(K * (c[None] - c[:, None]) / 2)
    return L, dL, pi, V, sig, m

def slope(L, dL, pi, t):
    """L1 norm of pi^T int_0^t e^{(t-u)L} dL e^{uL} du = pi^T dL int e^{uL}: augmented exponential."""
    n = len(L); A = np.zeros((n + 1, n + 1)); A[0, 1:] = pi @ dL; A[1:, 1:] = L
    return np.abs(expm(A * t)[0, 1:]).sum()

def ratios(K, c, t):
    L, dL, pi, V, sig, m = setup(K, c); s = slope(L, dL, pi, t); M = m * math.sqrt(max(sig, 0) * t / 2)
    return dict(S=s, V=V, m=m, Sig=sig * t, M=M,
                gap=s - math.sqrt(V) - M, gap2=s - 2 * math.sqrt(V) - M)

# ---------- 1. the analytic counterexample: 6-ring, c alternates, m = 0 ----------
def ring(f, g, q, u):
    """Fluxes f forward, g backward on every edge; weights: slow q, fast u.
    order: + slow, - fast, + slow, - slow, + fast, - slow"""
    w = [q, u, q, q, u, q]; K = [[0] * 6 for _ in range(6)]
    for x in range(6):
        K[x][(x + 1) % 6] = Fr(f, w[x]); K[x][(x - 1) % 6] = Fr(g, w[x])
    return K, w, [1, -1, 1, -1, 1, -1]

def certificate(f, g, q, u, t, N):
    """Exact rational proof that corr(t) = <c, e^{tL} c>_pi < 0, hence S_t >= 1 - corr > 1 = sqrt Var.
    Returns rational upper bound on e^{Lam t} * corr."""
    K, w, c = ring(f, g, q, u); lam = max(sum(r) for r in K); z = lam * t; W = sum(w)
    v = [Fr(x) for x in c]; term = Fr(1); tot = Fr(0)
    for k in range(N + 1):
        tot += term * sum(w[i] * c[i] * v[i] for i in range(6)) / W
        v = [v[i] + sum(K[i][j] * (v[j] - v[i]) for j in range(6)) / lam for i in range(6)]
        term = term * z / (k + 1)
    assert z < N + 2
    return tot + term / (1 - z / (N + 2)), lam

def gillespie(K, w, c, t, n, rng):
    K = np.array(K, float); r = K.sum(1); P = np.cumsum(K / r[:, None], 1)
    x = rng.choice(6, n, p=np.array(w) / sum(w)); x0 = x.copy(); T = rng.exponential(1 / r[x]); act = T < t
    while act.any():
        i = np.where(act)[0]; x[i] = (rng.random(len(i))[:, None] > P[x[i]]).sum(1)
        T[i] += rng.exponential(1 / r[x[i]]); act[i] = T[i] < t
    y = 1 - np.array(c)[x0] * np.array(c)[x]; return y.mean(), y.std() / math.sqrt(n)

def big_ring(n, eps, A):
    """2n phases (n of each hand), consecutive equal hands joined through a fast opposite state."""
    seq = []
    for h in (1, -1):
        for i in range(n):
            seq.append((h, 1.0))
            if i < n - 1: seq.append((-h, eps))
    N = len(seq); K = np.zeros((N, N)); c = np.array([s[0] for s in seq], float)
    for x, (h, w) in enumerate(seq):
        K[x, (x + 1) % N] = 1 / w; K[x, (x - 1) % N] = math.exp(-A) / w
    return K, c

def main():
    t0 = time.time(); res = {}; rng = np.random.default_rng(20261222)
    say("[numerics] 1. six-state ring, every edge flips c, m = 0, Var = 1")
    K, w, c = ring(1000, 1, 1000, 10); Kf = np.array(K, float); cf = np.array(c, float)
    best = max(((ratios(Kf, cf, t)["S"], t) for t in np.linspace(.2, 5, 97)))
    r = ratios(Kf, cf, best[1]); say(f"   rates f=1000,g=1,slow=1000,fast=10: S={r['S']:.6f} at t={best[1]:.3f}, sqrtVar={math.sqrt(r['V']):.6f}, m={r['m']:.1e}, Sigma={r['Sig']:.3f} -> R = inf")
    res["ring6"] = r | dict(t=best[1])
    say(f"   limit fast->0, g->0: 1+exp(-3pi/4)/sqrt2 = {1+math.exp(-.75*math.pi)/math.sqrt(2):.6f} (readout w=c, t=3pi/4)")
    ub, lam = certificate(1000, 1, 1000, 10, Fr(12, 5), 600)
    say(f"[symbolic] exact rational certificate, t=12/5, uniformization to N=600 + tail: e^(Lam t) corr <= {'NEGATIVE' if ub<0 else 'not negative'}; corr <= {float(ub*Fr(math.exp(-float(lam*Fr(12,5))))):.6f}")
    assert ub < 0; res["certificate_negative"] = True
    mean, se = gillespie(K, w, c, 2.4, 400000, rng)
    ex = 1 - (np.array(w)/sum(w)*cf) @ expm(gen(Kf)*2.4) @ cf
    say(f"   Gillespie (w=c, t=2.4): {mean:.4f} +- {se:.4f}; expm {ex:.4f}")
    res["gillespie"] = [mean, se, ex]
    say("[numerics] 2. constant 2 is needed: larger rings, m = 0, Var = 1"); res["big"] = []
    for n in (2, 4, 8, 16, 32, 64):
        Kb, cb = big_ring(n, 1e-3, 12.); s = max(ratios(Kb, cb, n * x)["S"] for x in np.linspace(.6, 1.2, 13))
        say(f"   {len(cb):4d} states: S/sqrtVar = {s:.4f}"); res["big"].append([len(cb), s])

    say("[numerics] 3. adversarial search, gap = S - sqrtVar - M (>0 refutes), scale Var+m^2 = 1")
    def masks(N):
        full = [(i, j) for i in range(N) for j in range(i)]
        cyc = [(i, (i + 1) % N) for i in range(N)] if N > 2 else [(1, 0)]
        d = {"complete": full, "cycle": cyc}
        if N >= 4: d["shortcut"] = cyc + [(0, N // 2)]; d["bipartite"] = [(i, j) for i, j in full if (i - j) % 2]
        return d
    res["search"] = []
    for N in range(2, 7):
        for name, E in masks(N).items():
            def unpack(p):
                K = np.zeros((N, N)); k = len(E)
                for a, (i, j) in enumerate(E): K[i, j] = math.exp(p[2*a]); K[j, i] = math.exp(p[2*a+1])
                return K, np.array(p[2*k:2*k+N]), math.exp(p[-1])
            def obj(p, key="gap"):
                try:
                    r = ratios(*unpack(p)); sc = math.sqrt(r["V"] + r["m"] ** 2)
                    v = r[key] / sc if sc > 1e-9 else -1
                    return -v if np.isfinite(v) else 1.
                except (ValueError, np.linalg.LinAlgError, FloatingPointError, OverflowError): return 1.
            b = [(-10, 10)] * (2 * len(E)) + [(-1, 1)] * N + [(-4, 4)]
            de = differential_evolution(obj, b, seed=N, maxiter=60, popsize=6, tol=1e-9, polish=False)
            cand = [de.x] + [np.array([rng.uniform(*q) for q in b]) for _ in range(2)]
            if name == "cycle" and N == 6:   # seed with the analytic family
                p = []
                for a in range(6): p += [0. if a not in (1, 4) else 4.6, -7. if (a+1) % 6 not in (1, 4) else -2.4]
                cand.append(np.array(p + [1, -1, 1, -1, 1, -1, math.log(2.4)]))
            val, x = 9, None
            for q in cand:
                for meth in ("L-BFGS-B", "Powell"):
                    o = minimize(obj, q, method=meth, bounds=b, options=dict(maxiter=60)); q = o.x
                    if o.fun < val: val, x = o.fun, o.x
            Kx, cx, tx = unpack(x); r = ratios(Kx, cx, tx); g2 = -obj(x, "gap2")
            R = (r["S"] - math.sqrt(r["V"])) / r["M"] if r["M"] > 1e-12 else float("inf")
            say(f"   N={N} {name:9s} max gap {-val:+.6f}  R={R:9.3f}  corrected gap {g2:+.4f}")
            res["search"].append(dict(N=N, graph=name, gap=-val, R=R, gap2=g2, K=Kx.tolist(), c=cx.tolist(), t=tx, **{k: r[k] for k in ("S","V","m","Sig")}))
    say("[numerics] 4. corrected bound on random networks (violations must be 0)")
    viol = 0; mx = -9
    for _ in range(4000):
        N = rng.integers(2, 7); K = np.exp(rng.uniform(-10, 10, (N, N)) * rng.random()); np.fill_diagonal(K, 0)
        c = rng.choice([-1., 0, 1], N) if rng.random() < .5 else rng.normal(size=N)
        if np.ptp(c) == 0: continue
        r = ratios(K, c, math.exp(rng.uniform(-6, 4))); C = r["gap2"] / math.sqrt(r["V"] + r["m"]**2); mx = max(mx, C); viol += C > 1e-7
    say(f"   violations {viol}, max scaled gap {mx:.4f}"); res["random"] = [int(viol), mx]
    say(f"   elapsed {time.time()-t0:.0f} s")
    (OUT/"falsify_conj1.log").write_text("\n".join(LOG)+"\n"); (OUT/"falsify_conj1.json").write_text(json.dumps(res, indent=1, default=float))
if __name__ == "__main__": main()
