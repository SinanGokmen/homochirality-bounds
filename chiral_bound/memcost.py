"""Memory cost of chiral selection: linear response to a parity-violating energy (vertex)
perturbation in an arbitrary finite Markov jump process, and its dissipation bounds.

Setting (continuous time): rates k_xy, stationary law pi (the unbiased, racemic steady state).
Parity violation shifts the free energy along the chirality c:

    k_xy(eps) = k_xy exp(eps (c_y - c_x)/2).

Start at pi and read w(X_t) with |w| <= 1 after time t. The selection slope is
s_t = d/deps E[w(X_t)] at 0. Its maximum over readouts is the L1 norm of (I - e^{tL^T}) dpi,
where dpi is the static response.

Fluxes F_xy = pi_x k_xy, traffic T = (F + F^T)/2, current J = (F - F^T)/2.

Exact structure:
    static response density h = dpi/pi solves  L* h = L_s c       (L_s = (L + L*)/2)
    slope                      s_t = E_s(G_t, c),  G_t = int_0^t P_u w du  (Dirichlet form of L_s)

Rigorous bound (Lean `memory_cost_bound`, discrete time; continuous time via uniformisation):
    |s_t| <= 2 sqrt(Var_pi c) + sqrt(t * chi),  chi = min_a sum_{x!=y} (c_x - a)^2 J_xy^2 / F_xy
Per edge J^2 (1/F_xy + 1/F_yx) = sigma_e sinh(A_e)/(2 A_e) (Lean `edge_dissipation`), so
    chi <= ||c - a||^2 cosh(A_max)/2 * sigma     (Lean `edge_dissipation_le`).
In detailed balance (J = 0), chi = 0: no memory without dissipation (`no_memory_without_current`).

Conjecture (numerical evidence only):
    |s_t| <= sqrt(Var_pi c) + m_max sqrt(Sigma_t / 2),  Sigma_t = sigma t,
    m_max = max over edges |(c_x + c_y)/2 - E_pi c|.
This is the response-TUR constant of Ptaszynski-Aslyamov-Esposito (barrier perturbations,
proven in PRL 134, 157101 (2025)), extended to energy perturbations with the equilibrium
fluctuation-dissipation term.
"""
from __future__ import annotations

import numpy as np
from scipy.linalg import expm


def generator(K: np.ndarray) -> np.ndarray:
    L = np.array(K, dtype=float)
    np.fill_diagonal(L, 0.0)
    np.fill_diagonal(L, -L.sum(axis=1))
    return L


def stationary(L: np.ndarray) -> np.ndarray:
    n = len(L)
    M = L.T.copy()
    M[-1, :] = 1.0
    b = np.zeros(n)
    b[-1] = 1.0
    return np.linalg.solve(M, b)


def fluxes(K: np.ndarray, pi: np.ndarray):
    F = pi[:, None] * np.array(K, dtype=float)
    np.fill_diagonal(F, 0.0)
    return F, (F + F.T) / 2, (F - F.T) / 2


def entropy_rate(F: np.ndarray) -> float:
    m = (F > 0) & (F.T > 0)
    lg = np.zeros_like(F)
    lg[m] = np.log(F[m] / F.T[m])
    return float(0.5 * np.sum((F - F.T) * lg))


def max_affinity(F: np.ndarray) -> float:
    m = (F > 0) & (F.T > 0)
    return float(np.abs(np.log(F[m] / F.T[m])).max()) if m.any() else 0.0


def residual_rate(F: np.ndarray, J: np.ndarray, c: np.ndarray) -> float:
    """chi = min_a sum_{x != y} (c_x - a)^2 J_xy^2 / F_xy (Fisher rate of the residual score)."""
    q = np.where(F > 0, J ** 2 / np.where(F > 0, F, 1.0), 0.0).sum(axis=1)
    if q.sum() == 0:
        return 0.0
    a = float(q @ c / q.sum())
    return float(q @ (c - a) ** 2)


def static_response(K: np.ndarray, c: np.ndarray, pi: np.ndarray | None = None) -> np.ndarray:
    """dpi/deps for k_xy -> k_xy exp(eps (c_y - c_x)/2) (exact linear solve)."""
    L = generator(K)
    if pi is None:
        pi = stationary(L)
    dL = generator(np.array(K, dtype=float) * (c[None, :] - c[:, None]) / 2)
    M = L.T.copy()
    M[-1, :] = 1.0
    rhs = -(dL.T @ pi)
    rhs[-1] = 0.0
    return np.linalg.solve(M, rhs)


def analyse(K: np.ndarray, c: np.ndarray, ts) -> dict:
    """Slope curve and all bound ingredients for one mechanism."""
    K = np.array(K, dtype=float)
    c = np.asarray(c, dtype=float)
    L = generator(K)
    pi = stationary(L)
    F, T, J = fluxes(K, pi)
    dpi = static_response(K, c, pi)
    cb = float(pi @ c)
    var = float(pi @ (c - cb) ** 2)
    sigma = entropy_rate(F)
    chi = residual_rate(F, J, c)
    edges = (F > 0) | (F.T > 0)
    np.fill_diagonal(edges, False)
    mm = np.abs((c[:, None] + c[None, :]) / 2 - cb)
    m_max = float(mm[edges].max()) if edges.any() else 0.0
    w_, V = np.linalg.eig(L.T)
    coef = np.linalg.solve(V, dpi)
    ts = np.asarray(ts, dtype=float)
    s = np.array([np.abs(dpi - np.real(V @ (np.exp(w_ * t) * coef))).sum() for t in ts])
    return dict(t=ts, s=s, var=var, sigma=sigma, chi=chi, m_max=m_max,
                A_max=max_affinity(F), pi=pi, dpi=dpi, F=F, T=T, J=J)


def rigorous_bound(r: dict) -> np.ndarray:
    return 2 * np.sqrt(r["var"]) + np.sqrt(r["t"] * r["chi"])


def conjecture_ratio(r: dict) -> float:
    """max_t (s_t - sqrt Var)_+^2 / (m_max^2 Sigma_t / 2); the conjecture says <= 1."""
    den = r["m_max"] ** 2 * r["sigma"] * r["t"] / 2
    ex = np.maximum(r["s"] - np.sqrt(r["var"]), 0.0) ** 2
    ok = den > 1e-300
    if not ok.any():
        return 0.0 if ex.max() < 1e-20 else np.inf
    return float(np.max(ex[ok] / den[ok]))


def random_network(rng, n: int, drive: float, dens: float = 0.6, barrier: float = 1.5):
    """Random connected, microscopically reversible network with energies, barriers, forces."""
    A = rng.random((n, n)) < dens
    A |= A.T
    for i in range(n):
        A[i, (i + 1) % n] = A[(i + 1) % n, i] = True
    np.fill_diagonal(A, False)
    B = rng.normal(0, barrier, (n, n))
    B = (B + B.T) / 2
    E = rng.normal(0, 1, n)
    Fo = rng.normal(0, drive, (n, n))
    Fo = (Fo - Fo.T) / 2
    return np.exp(-B + (E[:, None] - E[None, :]) / 2 + Fo / 2) * A


def counter_model(M: int, dmu: float, kc: float = 1.0, kn: float = 1.0):
    """One molecule {A, L, D} x counter k in 0..M (state 3k + mol).

    A,k -> L,k+1 and A,k -> D,k-1 count; L -> A and D -> A do not. Each cycle has affinity dmu.
    """
    n = 3 * (M + 1)
    K = np.zeros((n, n))
    ef, er = np.exp(dmu / 4), np.exp(-dmu / 4)
    for k in range(M + 1):
        A, Ls, Ds = 3 * k, 3 * k + 1, 3 * k + 2
        if k < M:
            K[A, 3 * (k + 1) + 1] = kc * ef
            K[3 * (k + 1) + 1, A] = kc * er
        if k > 0:
            K[A, 3 * (k - 1) + 2] = kc * ef
            K[3 * (k - 1) + 2, A] = kc * er
        K[Ls, A] = kn * ef
        K[A, Ls] = kn * er
        K[Ds, A] = kn * ef
        K[A, Ds] = kn * er
    c = np.tile([0.0, 1.0, -1.0], M + 1)
    return K, c


def adversarial_search(rng, n: int, restarts: int = 4, ts=None, maxiter: int = 3000):
    """Nelder-Mead + Powell search for a counterexample to the conjecture (full graph)."""
    from scipy.optimize import minimize
    if ts is None:
        ts = np.concatenate([[0.0], np.logspace(-2, 3, 30)])
    off = ~np.eye(n, dtype=bool)

    def unpack(p):
        K = np.zeros((n, n))
        K[off] = np.exp(np.clip(p[: n * (n - 1)], -12, 12))
        return K, np.tanh(p[n * (n - 1):])

    def score(p):
        K, c = unpack(p)
        try:
            r = analyse(K, c, ts)
        except np.linalg.LinAlgError:
            return 0.0
        if np.any(r["pi"] < -1e-12):
            return 0.0
        assert np.all(r["s"] <= rigorous_bound(r) * (1 + 1e-6) + 1e-12)
        den = np.sqrt(r["m_max"] ** 2 * r["sigma"] * r["t"][1:] / 2) + 1e-300
        # signed version of sqrt(conjecture ratio): informative also below the equilibrium term
        return float(np.max((r["s"][1:] - np.sqrt(r["var"])) / den))

    best = 0.0
    for _ in range(restarts):
        p0 = np.concatenate([rng.normal(0, 2, n * (n - 1)), rng.normal(0, 1, n)])
        res = minimize(lambda p: -score(p), p0, method="Nelder-Mead",
                       options=dict(maxiter=maxiter, xatol=1e-6, fatol=1e-9))
        res = minimize(lambda p: -score(p), res.x, method="Powell",
                       options=dict(maxiter=maxiter))
        best = max(best, score(res.x))
    return best ** 2


# --- the discrete-time statement proved in Lean (MemoryCost.lean) ---

def vscore(P: np.ndarray, c: np.ndarray) -> np.ndarray:
    """Lean `vscore`: off-diagonal (c_y - c_x)/2, lazy diagonal compensates."""
    X = (c[None, :] - c[:, None]) / 2
    d = -(P * (c[None, :] - c[:, None])).sum(axis=1) / (2 * np.diag(P))
    np.fill_diagonal(X, d)
    return X


def sens(P: np.ndarray, xi: np.ndarray, w: np.ndarray, n: int) -> np.ndarray:
    """Lean `sens` recursion: E0_x[w(X_n) Z_n]."""
    s = np.zeros(len(P))
    g = np.asarray(w, dtype=float).copy()
    for _ in range(n):
        s = (P * xi) @ g + P @ s
        g = P @ g
    return s


def lean_bound(P: np.ndarray, pi: np.ndarray, c: np.ndarray, n: int, a: float, k: float) -> float:
    """Right-hand side of Lean `memory_cost_bound`."""
    F = pi[:, None] * P
    J = (F - F.T) / 2
    with np.errstate(divide="ignore", invalid="ignore"):
        res = np.where(F > 0, (c[:, None] - a) ** 2 * J ** 2 / F, 0.0).sum()
    return 2 * np.sqrt(pi @ (c - k) ** 2) + np.sqrt(n * res)
