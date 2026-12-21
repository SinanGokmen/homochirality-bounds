"""Equilibrium (Gibbs) listening vs kinetic listening: information, events and dissipation.

Model: one aggregate of m molecules, state j = number of L (0..m), chirality c = 2j - m.
Mean-field (Curie-Weiss) homochiral coupling J in kT units:

    log pi0(j) = log C(m, j) + J c^2 / (2m) + const      (mirror-symmetric reference)

J = 0 is a pool of m independent molecules; J > 1 is a bistable, homochiral aggregate.

Dynamics: single-molecule racemisation flips, in detailed balance with pi0,

    a+(j)   = (m - j) exp(+g_j / 2)       j -> j+1   (a D becomes L)
    a-(j+1) = (j + 1) exp(-g_j / 2)       j+1 -> j
    g_j     = J ((c+2)^2 - c^2) / (2m)    with c = 2j - m.

Parity violation enters exactly as in the Lean CRN layer: a+ -> a+(1 + eps), a- -> a-(1 - eps)
(chirality chi = +1 / -1 per flip). The stationary law is then the Gibbs tilt
pi_eps = pi0 exp(eps' c) / Z(eps') with eps' = artanh(eps), the object of Equilibrium.lean.

Readout: w = sign(c) (m odd, no ties), i.e. P(L wins) - P(D wins).

Quantities (kT = 1, dissipation in units of k_B):
    var0        E_pi0[c^2]                      equilibrium listening count (Lean: slope^2 <= var0)
    delta_eq    E_pi_eps[w]                     equilibrium selection
    chi2        Z(2eps')/Z(eps')^2 - 1          Lean bound on delta_eq^2
    sigma_relax D(pi0 || pi_eps) = log Z(eps')  heat dissipated relaxing from the racemic to the
                                                biased equilibrium (detailed balance)
    sigma_lb    -1/2 log(1 - delta^2)           data-processing lower bound on sigma_relax
    n_relax     <rate>_eps / lambda_1           chiral events per relaxation time
    n_min       log(1 + delta^2)/log(1 + eta)   Lean event floor for reaching delta (any mechanism)
"""
from __future__ import annotations

from math import lgamma, log, log1p, atanh, tanh, cosh

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import logsumexp


def log_pi0(m: int, J: float) -> np.ndarray:
    j = np.arange(m + 1)
    c = 2 * j - m
    lc = np.array([lgamma(m + 1) - lgamma(k + 1) - lgamma(m - k + 1) for k in j])
    lp = lc + J * c.astype(float) ** 2 / (2 * m)
    return lp - logsumexp(lp)


def rates(m: int, J: float, eps: float):
    """Flip rates (up[j]: j -> j+1, down[j]: j -> j-1), PV-biased as a(1 + chi eps)."""
    j = np.arange(m + 1)
    c = (2 * j - m).astype(float)
    g = J * ((c + 2) ** 2 - c ** 2) / (2 * m)
    up = np.where(j < m, (m - j) * np.exp(g / 2), 0.0) * (1 + eps)
    gprev = J * (c ** 2 - (c - 2) ** 2) / (2 * m)
    down = np.where(j > 0, j * np.exp(-gprev / 2), 0.0) * (1 - eps)
    return up, down


def gibbs(m: int, J: float, eps: float) -> np.ndarray:
    """pi_eps = pi0 exp(eps' c)/Z with eps' = artanh(eps) (stationary law of `rates`)."""
    c = 2 * np.arange(m + 1) - m
    lp = log_pi0(m, J) + atanh(eps) * c
    return np.exp(lp - logsumexp(lp))


def readout(m: int) -> np.ndarray:
    return np.sign(2 * np.arange(m + 1) - m).astype(float)


def n_min(delta: float, eps: float) -> float:
    """Lean `pv_selection_bound`: (P_L - P_D)^2 <= (1+eta)^n - 1, eta = eps^2/(1-|eps|)^2."""
    eta = eps * eps / (1 - abs(eps)) ** 2
    return log1p(delta * delta) / log1p(eta)


def equilibrium(m: int, J: float, eps: float) -> dict:
    assert m % 2 == 1, "use odd m (no ties in the readout)"
    lp0 = log_pi0(m, J)
    p0 = np.exp(lp0)
    c = (2 * np.arange(m + 1) - m).astype(float)
    w = readout(m)
    ep = atanh(eps)
    logZ1 = logsumexp(lp0 + ep * c)
    logZ2 = logsumexp(lp0 + 2 * ep * c)
    pe = np.exp(lp0 + ep * c - logZ1)
    delta = float(pe @ w)
    var0 = float(p0 @ c ** 2)
    return dict(
        m=m, J=J, eps=eps,
        var0=var0,
        var0_per_m=var0 / m,
        slope=float(p0 @ (c * w)),
        delta_eq=delta,
        chi2=float(np.expm1(logZ2 - 2 * logZ1)),
        sigma_relax=float(logZ1),
        sigma_lb=float(-0.5 * log1p(-delta * delta)),
        n_min=n_min(delta, eps),
    )


def _sym(m: int, J: float, eps: float):
    up, down = rates(m, J, eps)
    d = -(up + down)
    e = np.sqrt(up[:-1] * down[1:])
    return d, e, up + down


def gap(m: int, J: float, eps: float) -> float:
    """Spectral gap lambda_1 of the biased generator (slowest relaxation rate)."""
    d, e, _ = _sym(m, J, eps)
    lam = eigh_tridiagonal(d, e, eigvals_only=True, select="i", select_range=(m - 1, m))
    return float(-lam[0])


def n_relax(m: int, J: float, eps: float) -> float:
    """Expected chiral events (flips) per relaxation time 1/lambda_1 at equilibrium."""
    _, _, r = _sym(m, J, eps)
    return float(gibbs(m, J, eps) @ r) / gap(m, J, eps)


def relaxation(m: int, J: float, eps: float, ts) -> dict:
    """Exact relaxation from the racemic reference pi0 under the biased dynamics.

    Returns delta(t) = E[w(X_t)], expected chiral events E[N_t] and dissipated entropy
    Sigma(t) = D(pi0 || pi_eps) - D(mu_t || pi_eps).
    """
    d, e, r = _sym(m, J, eps)
    lam, V = eigh_tridiagonal(d, e)
    pe = gibbs(m, J, eps)
    sq = np.sqrt(pe)
    mu0 = np.exp(log_pi0(m, J))
    w = readout(m)
    a = V.T @ (mu0 / sq)
    b = V.T @ (sq * w)
    g = V.T @ (sq * r)
    ts = np.asarray(ts, dtype=float)
    lam = np.minimum(lam, 0.0)
    zero = np.abs(lam) < 1e-14 * np.abs(d).max()
    E = np.exp(np.outer(ts, lam))
    delta = E @ (a * b)
    integ = np.where(zero[None, :], ts[:, None], np.expm1(np.outer(ts, lam)) / np.where(zero, 1.0, lam)[None, :])
    events = integ @ (a * g)
    mus = (E * a[None, :]) @ V.T * sq[None, :]
    mus = np.clip(mus, 1e-300, None)
    mus /= mus.sum(axis=1, keepdims=True)

    def kl(p, q):
        mask = p > 1e-300
        return float(np.sum(p[mask] * (np.log(p[mask]) - np.log(q[mask]))))

    d0 = kl(mu0, pe)
    sigma = np.array([d0 - kl(mu, pe) for mu in mus])
    return dict(t=ts, delta=delta, events=events, sigma=sigma, rmax=float(r.max()))


def mf_magnetisation(J: float) -> float:
    """Mean-field homochirality M solving M = tanh(J M) (0 for J <= 1)."""
    if J <= 1:
        return 0.0
    M = 1.0
    for _ in range(200):
        M = tanh(J * M)
    return M


def mf_barrier(J: float) -> float:
    """Free-energy barrier per molecule between the L and D states (kT units)."""
    M = mf_magnetisation(J)
    if M == 0:
        return 0.0
    s = log(2) - ((1 + M) / 2 * log(1 + M) + (1 - M) / 2 * log(1 - M))
    return -log(2) + J * M * M / 2 + s


def physical_requirements(eps: float, delta: float = 0.96, J_agg: float = 1.5) -> dict:
    """Closed-form requirements at a physical eps (Gaussian majority for the independent pool)."""
    from scipy.stats import norm
    z = norm.ppf((1 + delta) / 2)
    N_pool = (z / eps) ** 2
    M = mf_magnetisation(J_agg)
    m_agg = atanh(delta) / (eps * M)
    return dict(
        eps=eps,
        pool_molecules=N_pool,
        pool_sigma=N_pool * (-0.5 * log1p(-tanh(eps) ** 2)),
        aggregate_molecules=m_agg,
        aggregate_sigma=log(cosh(atanh(delta))),
        aggregate_barrier_kT=m_agg * mf_barrier(J_agg),
        sprt_events=atanh(delta) * delta / (eps * atanh(eps)),
        lean_events=n_min(delta, eps),
        sigma_lb=-0.5 * log1p(-delta * delta),
    )


def _mfpt_log(lp: np.ndarray, lup: np.ndarray, i: int, k: int) -> float:
    """log of the exact mean first-passage time i -> k (k > i) of a birth-death chain."""
    terms = [logsumexp(lp[: l + 1]) - lp[l] - lup[l] for l in range(i, k)]
    return float(logsumexp(terms))


def two_state_rate(m: int, J: float, eps: float) -> float:
    """lambda_1 of a bistable aggregate from exact well-to-well mean first-passage times.

    Robust in log space where the spectral gap is below float64 resolution.
    """
    up, down = rates(m, J, eps)
    pe = gibbs(m, J, eps)
    lp = np.log(pe)
    half = (m + 1) // 2
    jD = int(np.argmax(lp[:half]))
    jL = half + int(np.argmax(lp[half:]))
    t_DL = _mfpt_log(lp, np.log(np.where(up > 0, up, 1.0)), jD, jL)
    # L -> D: reflect the chain (j -> m - j swaps up and down)
    lpr = lp[::-1]
    lupr = np.log(np.where(down > 0, down, 1.0))[::-1]
    t_LD = _mfpt_log(lpr, lupr, m - jL, m - jD)
    return float(np.exp(-t_DL) + np.exp(-t_LD))


def events_to_fraction(m: int, J: float, eps: float, frac: float = 0.9) -> tuple[float, str]:
    """Expected chiral events until delta(t) reaches frac * delta_eq from the racemic start.

    Exact relaxation when the spectral gap is resolvable; otherwise (deep bistable wells) the
    two-state law delta(t) = delta_eq (1 - exp(-lambda_1 t)) with the exact MFPT rate.
    """
    eq = equilibrium(m, J, eps)
    _, _, r = _sym(m, J, eps)
    if gap(m, J, eps) > 1e-9 * r.max():
        ts = np.concatenate([[0.0], np.logspace(-4, 14, 2400)])
        rel = relaxation(m, J, eps, ts)
        target = frac * eq["delta_eq"]
        k = int(np.argmax(rel["delta"] >= target))
        if rel["delta"][k] >= target and k > 0:
            a = (target - rel["delta"][k - 1]) / (rel["delta"][k] - rel["delta"][k - 1])
            return float(rel["events"][k - 1] + a * (rel["events"][k] - rel["events"][k - 1])), "exact"
    lam = two_state_rate(m, J, eps)
    rbar = float(gibbs(m, J, eps) @ r)
    return rbar * np.log(1 / (1 - frac)) / lam, "two-state"
