"""Decision domains: how large one must be, and how domains combine (Aggregation.lean).

Combination rules
    vote : the outcome depends on many domains (majority, mixing). Information adds up.
    race : one domain wins (the first nucleus or replicator takes over).
           Sign-blind rule: global selection = single-domain selection (blind_winner_iid).
           Poisson race with PV-biased rates: global selection = tanh(m eps) (nucleation_race_bound).

Causal cone (outside_irrelevant): a local decision hears only events that can reach it before it
commits. Suppose the decision reads a diffusively transported chirality signal, i.e. a
Gaussian-weighted local average. Its listening number (Listen.lean, (sum w)^2 / sum w^2) then
counts events in the effective volume (8 pi D t)^{d/2}. For a listening window tau:

    n_cone(tau) = q (8 pi D)^{d/2} tau^{1 + d/2} / (1 + d/2),   q = chiral events m^-3 s^-1.

Required window for n events: tau = [n (1 + d/2) / (q (8 pi D)^{d/2})]^{1/(1 + d/2)},
domain size xi = sqrt(8 pi D tau).
"""
from __future__ import annotations

from math import comb, log1p, pi, tanh

import numpy as np

R, T_K, NA, YEAR = 8.314462618, 298.15, 6.02214076e23, 3.15576e7


def eps_from_pved(dE: float, T: float = T_K) -> float:
    return dE / (2 * R * T)


def lean_floor(delta: float, eps: float) -> float:
    """Lean pv_selection_bound: events needed for selection delta."""
    eta = eps * eps / (1 - abs(eps)) ** 2
    return log1p(delta * delta) / log1p(eta)


def majority_selection(K: int, d1: float) -> float:
    """P(L) - P(D) for a majority of K (odd) independent domains, each with selection d1."""
    p = (1 + d1) / 2
    pl = sum(comb(K, k) * p ** k * (1 - p) ** (K - k) for k in range(K // 2 + 1, K + 1))
    return 2 * pl - 1


def race_selection(lam, x) -> float:
    """Poisson nucleation race, site rates lam e^{+-x}: P(L first) - P(D first)."""
    lam, x = np.asarray(lam, float), np.asarray(x, float)
    L, D = lam * np.exp(x), lam * np.exp(-x)
    return float((L.sum() - D.sum()) / (L.sum() + D.sum()))


def mc_race(rng, lam, x, trials=200_000) -> float:
    """Monte Carlo of the first nucleation among sites (exponential clocks)."""
    lam, x = np.asarray(lam, float), np.asarray(x, float)
    rates = np.concatenate([lam * np.exp(x), lam * np.exp(-x)])
    t = rng.exponential(1.0, (trials, len(rates))) / rates
    first = np.argmin(t, axis=1)
    return float(np.mean(np.where(first < len(lam), 1.0, -1.0)))


def mc_blind_winner(rng, K, d1, rule="first", trials=200_000, corr=0.5) -> float:
    """Domains with i.i.d. signs (selection d1) and correlated random timings; winner by a
    sign-blind rule ('first' or 'largest') or majority ('vote')."""
    s = np.where(rng.random((trials, K)) < (1 + d1) / 2, 1.0, -1.0)
    common = rng.normal(size=(trials, 1))
    times = np.sqrt(corr) * common + np.sqrt(1 - corr) * rng.normal(size=(trials, K))
    if rule == "first":
        return float(np.mean(s[np.arange(trials), np.argmin(times, axis=1)]))
    if rule == "largest":
        size = rng.lognormal(0, 1, (trials, K))
        return float(np.mean(s[np.arange(trials), np.argmax(size, axis=1)]))
    if rule == "vote":
        return float(np.mean(np.sign(s.sum(axis=1))))
    raise ValueError(rule)


def cone_events(q: float, D: float, tau: float, d: int = 3) -> float:
    return q * (8 * pi * D) ** (d / 2) * tau ** (1 + d / 2) / (1 + d / 2)


def required_window(n: float, q: float, D: float, d: int = 3) -> tuple[float, float]:
    """(tau [s], domain size xi [m]) for the cone to hold n chiral events."""
    tau = (n * (1 + d / 2) / (q * (8 * pi * D) ** (d / 2))) ** (1 / (1 + d / 2))
    return tau, float(np.sqrt(8 * pi * D * tau))


def gaussian_listening_volume(D: float, t: float, d: int = 3, L: float | None = None,
                              n: int = 201) -> float:
    """(int G)^2 / int G^2 for the diffusion kernel, by quadrature (check of (8 pi D t)^{d/2})."""
    s = np.sqrt(2 * D * t)
    L = L or 8 * s
    x = np.linspace(-L, L, n)
    g1 = np.exp(-x ** 2 / (2 * s * s)) / np.sqrt(2 * pi * s * s)
    dx = x[1] - x[0]
    one_d = (g1.sum() * dx) ** 2 / ((g1 ** 2).sum() * dx)
    return one_d ** d
