"""Open flow reactor with slow passage through a chiral pitchfork (Kondepudi-Nelson type).

Concentrations l, d; volume V (counts x = V * concentration). Control parameter lambda(t)
(chemostatted achiral feed) is swept linearly: lambda = lam0 + gamma * t.

    R1  0 -> L        V k0 lam (1+eps)      biased, s = +1
    R2  0 -> D        V k0 lam (1-eps)      biased, s = -1
    R3  L -> 2L       k1 lam xL (1+eps)     biased, s = +1
    R4  D -> 2D       k1 lam xD (1-eps)     biased, s = -1
    R5  2L -> L       kr xL (xL-1) / V      saturation
    R6  2D -> D       kr xD (xD-1) / V
    R7  L + D -> 0    k2 xL xD / V          mutual antagonism
    R8  L -> 0        phi xL                outflow
    R9  D -> 0        phi xD

Mean field: l' = k0 lam + (k1 lam - phi) l - kr l^2 - k2 l d. With k2 > kr the racemic state
loses stability to the antisymmetric mode, eigenvalue r = k1 lam - phi - 2 kr c (c = l = d).

Exact: chemical master equation on a truncated grid, with the tangent (d/d eps) system,
    p' = Q p,   q' = Q q + Q_eps p,   S = sum_x sign(xL - xD) q(x, T).
F = int E0[biased propensity] dt = expected number of biased events (continuous-time path
Fisher information for the eps parameter), so the theorem gives S <= sqrt(F).

Linear noise (kernel) prediction along the deterministic racemic trajectory c(t):
    S_lna = sqrt(2/pi) int w R_b dt / sqrt(int w^2 R_n dt),   w(t) = exp(int_t^T r ds),
R_b = rate of biased events, R_n = rate of all events that change xL - xD.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import scipy.sparse as sp
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import expm_multiply


@dataclass
class KNParams:
    V: float = 40.0
    k0: float = 0.1
    k1: float = 1.0
    kr: float = 1.0
    k2: float = 3.0
    phi: float = 1.0
    lam0: float = 0.8
    lam1: float = 2.5
    gamma: float = 0.01      # d lambda / dt
    Xmax: int = 110

    @property
    def T(self):
        return (self.lam1 - self.lam0) / self.gamma

    def lam(self, t):
        return self.lam0 + self.gamma * t


def critical_lambda(P: KNParams) -> float:
    """r = 0 on the racemic branch: mu^2 = 2 k0 lam (kr + k2)/ (2 kr)... solved numerically."""
    from scipy.optimize import brentq

    def r_of(lam):
        mu = P.k1 * lam - P.phi
        c = (mu + np.sqrt(mu * mu + 4 * P.k0 * lam * (P.kr + P.k2))) / (2 * (P.kr + P.k2))
        return mu - 2 * P.kr * c
    return brentq(r_of, 1e-6, 50.0)


# ------------------------------------------------------------------ master equation

def _generators(P: KNParams):
    """Q = A + lam B,  Q_eps = lam Bs  (B: production, Bs: signed production)."""
    X = P.Xmax
    n = (X + 1) ** 2
    xL, xD = np.divmod(np.arange(n), X + 1)

    def idx(a, b):
        return a * (X + 1) + b

    rowsA, colsA, valsA = [], [], []
    rowsB, colsB, valsB, valsBs = [], [], [], []

    def add(store, src, dst, rate, sign=None):
        ok = (rate > 0)
        src, dst, rate = src[ok], dst[ok], rate[ok]
        if store == "A":
            rowsA.extend(dst); colsA.extend(src); valsA.extend(rate)
            rowsA.extend(src); colsA.extend(src); valsA.extend(-rate)
        else:
            s = sign[ok] if np.ndim(sign) else np.full(len(rate), sign)
            rowsB.extend(dst); colsB.extend(src); valsB.extend(rate); valsBs.extend(s * rate)
            rowsB.extend(src); colsB.extend(src); valsB.extend(-rate); valsBs.extend(-s * rate)

    src = np.arange(n)
    # production (lambda-proportional): R1-R4, blocked at the grid edge
    canL, canD = xL < X, xD < X
    add("B", src[canL], idx(xL[canL] + 1, xD[canL]),
        (P.V * P.k0 + P.k1 * xL[canL]).astype(float), +1.0)
    add("B", src[canD], idx(xL[canD], xD[canD] + 1),
        (P.V * P.k0 + P.k1 * xD[canD]).astype(float), -1.0)
    # destruction (lambda-independent)
    m = xL >= 1
    add("A", src[m], idx(xL[m] - 1, xD[m]),
        P.kr * xL[m] * (xL[m] - 1) / P.V + P.phi * xL[m])
    m = xD >= 1
    add("A", src[m], idx(xL[m], xD[m] - 1),
        P.kr * xD[m] * (xD[m] - 1) / P.V + P.phi * xD[m])
    m = (xL >= 1) & (xD >= 1)
    add("A", src[m], idx(xL[m] - 1, xD[m] - 1), P.k2 * xL[m] * xD[m] / P.V)
    A = sp.csr_matrix((valsA, (rowsA, colsA)), shape=(n, n))
    B = sp.csr_matrix((valsB, (rowsB, colsB)), shape=(n, n))
    Bs = sp.csr_matrix((valsBs, (rowsB, colsB)), shape=(n, n))
    rb = 2 * P.V * P.k0 + P.k1 * (xL + xD)        # biased propensity per unit lambda
    return A, B, Bs, xL, xD, rb


@dataclass
class KNResult:
    S: float
    F: float
    C0: float
    edge_mass: float
    t: np.ndarray
    prof: np.ndarray      # dS/dt (listening profile in time)
    fdot: np.ndarray      # dF/dt


def solve_me(P: KNParams, n_steps: int = 400, profile: bool = True) -> KNResult:
    A, B, Bs, xL, xD, rb = _generators(P)
    n = A.shape[0]
    T = P.T
    dt = T / n_steps
    tm = (np.arange(n_steps) + 0.5) * dt
    p = np.zeros(n); p[0] = 1.0
    q = np.zeros(n)
    w = np.sign(xL - xD).astype(float)
    Ps = []
    F = 0.0
    fdot = np.zeros(n_steps)
    for k in range(n_steps):
        lam = P.lam(tm[k])
        Q = (A + lam * B).tocsr()
        Qe = (lam * Bs).tocsr()
        big = sp.bmat([[Q, None], [Qe, Q]], format="csr")
        if profile:
            Ps.append(p.copy())
        y = expm_multiply(big * dt, np.concatenate([p, q]))
        p_new, q = y[:n], y[n:]
        fdot[k] = 0.5 * lam * (rb @ p + rb @ p_new)
        F += fdot[k] * dt
        p = p_new
    S = float(w @ q)
    C0 = float(np.abs(w) @ p)
    edge = float(p[(xL >= P.Xmax - 3) | (xD >= P.Xmax - 3)].sum())
    prof = np.zeros(n_steps)
    if profile:
        # adjoint: M(t) = E[w | X_t], M' = -Q^T M; profile_k = dt * p_k^T Qe^T M_k (midpoint)
        M = w.copy()
        for k in range(n_steps - 1, -1, -1):
            lam = P.lam(tm[k])
            Qt = (A + lam * B).T.tocsr()
            M_half = expm_multiply(Qt * (dt / 2), M)
            pk = expm_multiply((A + lam * B).tocsr() * (dt / 2), Ps[k])
            prof[k] = float(pk @ ((lam * Bs).T @ M_half))
            M = expm_multiply(Qt * dt, M)
    return KNResult(S=S, F=F, C0=C0, edge_mass=edge, t=tm, prof=prof, fdot=fdot)


# ------------------------------------------------------------------ linear noise prediction

def lna(P: KNParams, n_grid: int = 4000) -> dict:
    """Kernel prediction along the deterministic racemic trajectory."""
    def rhs(t, y):
        c = y[0]
        lam = P.lam(t)
        return [P.k0 * lam + (P.k1 * lam - P.phi) * c - (P.kr + P.k2) * c * c]
    t = np.linspace(0, P.T, n_grid)
    sol = solve_ivp(rhs, (0, P.T), [0.0], t_eval=t, rtol=1e-9, atol=1e-12)
    c = sol.y[0]
    lam = P.lam(t)
    r = P.k1 * lam - P.phi - 2 * P.kr * c
    Rb = P.V * 2 * (P.k0 * lam + P.k1 * lam * c)
    Rn = Rb + P.V * 2 * (P.phi * c + P.kr * c * c)
    # w(t) = exp(int_t^T r); normalise at the maximum to avoid overflow
    cum = np.concatenate([[0.0], np.cumsum(0.5 * (r[1:] + r[:-1]) * np.diff(t))])
    logw = cum[-1] - cum
    logw -= logw.max()
    w = np.exp(logw)
    num = np.trapezoid(w * Rb, t)
    den = np.sqrt(np.trapezoid(w * w * Rn, t))
    S = np.sqrt(2 / np.pi) * num / den
    F = np.trapezoid(Rb, t)
    prof = np.sqrt(2 / np.pi) * w * Rb / den       # dS/dt
    # effective listening window: biased events inside the kernel
    n_eff = num ** 2 / np.trapezoid(w * w * Rb, t)
    return dict(S=S, F=F, t=t, prof=prof, r=r, c=c, Rb=Rb, Rn=Rn, w=w, n_eff=n_eff,
                rho=np.trapezoid(w * w * Rb, t) / np.trapezoid(w * w * Rn, t))


# ------------------------------------------------------------------ chemical Langevin check

def cle_slope(P: KNParams, n_paths: int = 100_000, dt: float = 0.005, eps0: float | None = None,
              seed: int = 0) -> tuple[float, float]:
    """S from the chemical Langevin equation by a common-random-numbers central difference.

    Concentrations l, d with noise sqrt(propensity / V^2) per reaction channel (Euler-
    Maruyama, reflected at 0). Returns (S, standard error).
    """
    rng = np.random.default_rng(seed)
    if eps0 is None:
        eps0 = 0.02 / np.sqrt(P.V)
    n_steps = int(round(P.T / dt))
    res = []
    for e in (+eps0, -eps0):
        rng_e = np.random.default_rng(seed)
        l = np.zeros(n_paths); d = np.zeros(n_paths)
        for k in range(n_steps):
            lam = P.lam((k + 0.5) * dt)
            aL = (P.k0 * lam + P.k1 * lam * l) * (1 + e)
            aD = (P.k0 * lam + P.k1 * lam * d) * (1 - e)
            bL = P.kr * l * l + P.phi * l
            bD = P.kr * d * d + P.phi * d
            c7 = P.k2 * l * d
            z = rng_e.standard_normal((5, n_paths)) * np.sqrt(dt / P.V)
            l_new = l + (aL - bL - c7) * dt + np.sqrt(aL) * z[0] - np.sqrt(bL) * z[1] \
                - np.sqrt(c7) * z[4]
            d_new = d + (aD - bD - c7) * dt + np.sqrt(aD) * z[2] - np.sqrt(bD) * z[3] \
                - np.sqrt(c7) * z[4]
            l, d = np.abs(l_new), np.abs(d_new)
        res.append(np.sign(l - d))
    diff = (res[0] - res[1]) / (2 * eps0)
    return float(diff.mean()), float(diff.std(ddof=1) / np.sqrt(n_paths))


def stationary_slope(P: KNParams, lam: float) -> dict:
    """Stationary distribution at fixed lambda and its eps-derivative (bistable switching).

    Q p = 0, sum p = 1;  Q q = -Q_eps p, sum q = 0;  S_stat = sum sign(xL - xD) q.
    Also returns the stationary biased-event rate (F per unit time).
    """
    from scipy.sparse.linalg import spsolve
    A, B, Bs, xL, xD, rb = _generators(P)
    n = A.shape[0]
    Q = (A + lam * B).tolil()
    Qe = (lam * Bs).tocsr()
    Qn = Q.copy()
    Qn[0, :] = np.ones(n)            # replace one equation by the normalisation
    rhs = np.zeros(n); rhs[0] = 1.0
    p = spsolve(Qn.tocsc(), rhs)
    rhs2 = -(Qe @ p); rhs2[0] = 0.0
    q = spsolve(Qn.tocsc(), rhs2)
    w = np.sign(xL - xD)
    return dict(S=float(w @ q), Fdot=float(lam * rb @ p), C0=float(np.abs(w) @ p))


def final_G(P: KNParams, eps: float, n_steps: int = 200) -> float:
    """P_eps(L) - P_eps(D) at the end of the sweep (biased master equation, for checks)."""
    A, B, Bs, xL, xD, rb = _generators(P)
    n = A.shape[0]
    p = np.zeros(n); p[0] = 1.0
    dt = P.T / n_steps
    for k in range(n_steps):
        lam = P.lam((k + 0.5) * dt)
        p = expm_multiply(((A + lam * B + eps * lam * Bs) * dt).tocsr(), p)
    return float(np.sign(xL - xD) @ p)
