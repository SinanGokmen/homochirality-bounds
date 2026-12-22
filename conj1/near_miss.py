"""Second search: scale-free ratios with a floor on M, so that t -> 0 is not a trivial optimum.
R1 = (S - sqrt Var)/M  (> 1 refutes Conjecture 1);  C = (S - 2 sqrt Var)/M  (<= 1 by the theorem).
Constraint M >= 0.05 sqrt(Var + m^2). Deterministic; writes near_miss.{log,json}."""
import json, math, sys, time
import numpy as np
from pathlib import Path
from scipy.optimize import minimize
sys.path.insert(0, str(Path(__file__).parent))
from falsify_conj1 import ratios

OUT = Path(__file__).resolve().parent
def main():
    rng = np.random.default_rng(7); res = []; log = []; t0 = time.time()
    for N in (3, 4, 5, 6):
        E = [(i, j) for i in range(N) for j in range(N) if i != j]; k = len(E)
        def unpack(p):
            K = np.zeros((N, N))
            for a, (i, j) in enumerate(E): K[i, j] = math.exp(np.clip(p[a], -10, 10))
            return K, np.tanh(p[k:k+N]), math.exp(np.clip(p[-1], -4, 5))
        def f(p, key):
            r = ratios(*unpack(p)); sc = math.sqrt(r["V"] + r["m"]**2)
            pen = max(0, .05 * sc - r["M"]) / (sc + 1e-12) * 100
            v = (r["S"] - key * math.sqrt(r["V"])) / max(r["M"], .05 * sc, 1e-9)
            return -v + pen if np.isfinite(v) else 9.
        for key in (1, 2):
            best, bx = 9, None; T = time.time()
            while time.time() - T < 6:
                p = np.r_[rng.normal(0, 3, k), rng.normal(0, 1, N), rng.normal(0, 2)]
                for meth in ("L-BFGS-B", "Powell"):
                    o = minimize(f, p, args=(key,), method=meth, options=dict(maxiter=40)); p = o.x
                if o.fun < best: best, bx = o.fun, o.x
            K, c, t = unpack(bx); r = ratios(K, c, t)
            log.append(f"[numerics] N={N} complete, (S-{key}sqrtVar)/M max = {-best:.4f}  Var={r['V']:.2e} m={r['m']:.3f} Sigma={r['Sig']:.3g}")
            print(log[-1], flush=True)
            res.append(dict(N=N, key=key, ratio=-best, K=K.tolist(), c=c.tolist(), t=t, **r))
    (OUT/"near_miss.log").write_text("\n".join(log)+"\n"); (OUT/"near_miss.json").write_text(json.dumps(res, indent=1, default=float))
if __name__ == "__main__": main()
