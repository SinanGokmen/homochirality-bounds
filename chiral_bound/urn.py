"""Closed mechanisms without the L+D annihilation step: an urn on (n, l), d = n - l.

After n chiral events the state is the number l of L made so far. The next event is L
with probability qL(n, l) at eps = 0. The bias multiplies the L propensity by (1+eps) and
the D propensity by (1-eps). This is an O(N^2) exact DP, so it reaches N ~ 10^4.

Listening decomposition (per chiral event n = 0..N-1):
    f_n = E0[1 - m^2]                     information about eps entering at event n
    v_n = E0[(M_{n+1} - M_n)^2]           commitment made at event n, M_n = E0[w | state_n]
    p_n = E0[xi_n (M_{n+1} - M_n)]        sensitivity contributed (sum p_n = S)
Kunita-Watanabe:  S = sum p_n <= sum sqrt(f_n v_n) <= sqrt(F * Var w),
with equality iff M_{n+1} - M_n is proportional to the score increment xi_n.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from math import lgamma, log, exp

import numpy as np


def q_linear(N: int, kappa: float):
    """A + L -> 2L (k1 = 1), spontaneous k0 = kappa: Polya urn with alpha = kappa*N."""
    al = kappa * N

    def q(n, l):
        return (al + l) / (2 * al + n)
    q.name = f"linear(kappa={kappa:g})"
    return q


def q_coop(N: int, kappa: float, order: int = 2):
    """A + h L -> (h+1) L with falling-factorial kinetics, spontaneous k0 = kappa."""
    def ff(x):
        out = np.ones_like(x, dtype=float)
        for j in range(order):
            out = out * np.maximum(x - j, 0) / N
        return out

    def q(n, l):
        d = n - l
        uL = kappa + ff(l)
        uD = kappa + ff(d)
        return uL / (uL + uD)
    q.name = f"coop{order}(kappa={kappa:g})"
    return q


def q_threshold(c: int):
    """Fair coin until |l - d| >= c, then the leader is copied with certainty."""
    def q(n, l):
        diff = 2 * l - n
        return np.where(diff >= c, 1.0, np.where(-diff >= c, 0.0, 0.5))
    q.name = f"threshold(c={c})"
    return q


def q_voter():
    def q(n, l):
        return np.full(np.shape(l), 0.5)
    q.name = "voter"
    return q


@dataclass
class UrnResult:
    N: int
    S: float
    F: float
    C0: float        # P0(no tie) = Var0(w)
    G: float         # P_eps(L) - P_eps(D)
    Y: float         # E0 |l - d| / N
    p: np.ndarray = field(repr=False)
    f: np.ndarray = field(repr=False)
    v: np.ndarray = field(repr=False)

    @property
    def coupling(self):
        """S / sqrt(F Var w): 1 iff commitment moves in proportion to the evidence."""
        return self.S / np.sqrt(self.F * self.C0)


def solve_urn(N: int, q, eps: float = 0.0, profile: bool = True) -> UrnResult:
    l = np.arange(N + 1)
    w = np.sign(2 * l - N).astype(float)
    G, G0, S, F, Y = w.copy(), w.copy(), np.zeros(N + 1), np.zeros(N + 1), np.abs(2 * l - N) / N
    C = np.abs(w)
    store = [None] * (N + 1)
    if profile:
        store[N] = G0.astype(np.float64)
    for n in range(N - 1, -1, -1):
        ll = np.arange(n + 1)
        qL = np.clip(q(n, ll), 0.0, 1.0)
        qD = 1.0 - qL
        m = qL - qD
        den = 1.0 + m * eps
        up, dn = slice(1, n + 2), slice(0, n + 1)
        G = qL * (1 + eps) / den * G[up] + qD * (1 - eps) / den * G[dn]
        S = 2 * qL * qD * (G0[up] - G0[dn]) + qL * S[up] + qD * S[dn]
        F = (1 - m * m) + qL * F[up] + qD * F[dn]
        Y = qL * Y[up] + qD * Y[dn]
        C = qL * C[up] + qD * C[dn]
        G0 = qL * G0[up] + qD * G0[dn]
        if profile:
            store[n] = G0
    p = np.zeros(N); f = np.zeros(N); v = np.zeros(N)
    if profile:
        pi = np.ones(1)
        for n in range(N):
            ll = np.arange(n + 1)
            qL = np.clip(q(n, ll), 0.0, 1.0)
            qD = 1.0 - qL
            Mn, Mup, Mdn = store[n], store[n + 1][1:n + 2], store[n + 1][0:n + 1]
            p[n] = float(np.sum(pi * 2 * qL * qD * (Mup - Mdn)))
            f[n] = float(np.sum(pi * 4 * qL * qD))
            v[n] = float(np.sum(pi * (qL * (Mup - Mn) ** 2 + qD * (Mdn - Mn) ** 2)))
            nxt = np.zeros(n + 2)
            nxt[1:] += pi * qL
            nxt[:-1] += pi * qD
            pi = nxt
    return UrnResult(N=N, S=float(S[0]), F=float(F[0]), C0=float(C[0]), G=float(G[0]),
                     Y=float(Y[0]), p=p, f=f, v=v)


def yule_slope(N: int, kappa: float) -> float:
    """Large-N asymptotics of S for the linear urn (alpha = kappa N seeds per hand).

    Continuous-time embedding: L(t) ~ W_L exp((1+eps)t), D(t) ~ W_D exp((1-eps)t),
    W ~ Gamma(alpha). The winner is sign(log(W_L/W_D) + 2 eps t). With t = ln(1 + N/(2 alpha))
    this gives S = 4 f_X(0) t, where f_X(0) = Gamma(2a) / (Gamma(a)^2 4^a) is the density
    of X = log(W_L/W_D) at zero.
    """
    a = kappa * N
    fx0 = exp(lgamma(2 * a) - 2 * lgamma(a) - a * log(4.0))
    return 4.0 * fx0 * log(1.0 + N / (2.0 * a))
