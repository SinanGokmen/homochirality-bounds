"""Exact analysis of a closed stochastic Frank model with a parity-violating rate bias.

Species A (achiral), L and D in a closed vessel of N molecules (volume proportional to N):

    R1  A     -> L    w = k0 a          chirality sign +1
    R2  A     -> D    w = k0 a          sign -1
    R3  A + L -> 2L   w = k1 a l / N    sign +1
    R4  A + D -> 2D   w = k1 a d / N    sign -1
    R5  L + D -> P    w = k2 l d / N    sign  0   (mutual antagonism)

The bias multiplies each propensity by (1 + s*eps). Which hand wins depends only on the
embedded jump chain, so we work with that. Every step lowers 3a + l + d by exactly 2, so
the chain is a DAG and exact backward dynamic programming is possible. The run stops at
a = 0. After that only R5 fires, so the winner is sign(l - d) (0 on a tie).

Quantities at the racemic start (N, 0, 0):
    G      = P_eps(L) - P_eps(D)                     (exact, finite eps)
    S      = dG/deps at eps = 0                      (exact linear response)
    C0     = P_0(L) + P_0(D)                         (1 - P(tie))
    W      = E_0[Lambda^2] at eps (path chi^2 + 1)
    F      = path Fisher information at eps = 0
    steps  = expected number of jumps at eps = 0
    eta    = max over states of the one-step chi^2 (the Lean theorem's eta)
Bounds checked:
    |G| <= sqrt((W - 1) C0)              (Cauchy-Schwarz; Lean: cs_bound)
    |G| <= sqrt((1 + eta)^T - 1)         (Lean: selection_bound, T = max jumps)
    |S| <= sqrt(F C0) <= sqrt(F) <= sqrt(N)   (Cramér-Rao; one biased event per A)
"""
from __future__ import annotations

from dataclasses import dataclass, asdict

import numpy as np


@dataclass
class FrankResult:
    N: int
    k0: float
    k1: float
    k2: float
    eps: float
    G: float
    S: float
    G0: float
    C0: float
    W: float
    F: float
    steps: float
    eta: float
    T_max: int

    @property
    def cs_bound(self) -> float:
        return float(np.sqrt(max(self.W - 1.0, 0.0) * self.C0))

    @property
    def lean_bound(self) -> float:
        return float(np.sqrt(np.expm1(self.T_max * np.log1p(self.eta))))

    @property
    def fisher_bound(self) -> float:
        return float(np.sqrt(self.F * self.C0))

    def as_dict(self) -> dict:
        d = asdict(self)
        d.update(cs_bound=self.cs_bound, lean_bound=self.lean_bound,
                 fisher_bound=self.fisher_bound)
        return d


def t_max(N: int) -> int:
    """Maximum number of jumps before a = 0: N biased events plus at most (N-1)//2 R5."""
    return N + (N - 1) // 2


def solve(N: int, k0: float, k1: float, k2: float, eps: float = 0.0) -> FrankResult:
    if k0 <= 0:
        raise ValueError("k0 > 0 needed (otherwise the empty state is stuck)")
    if not abs(eps) < 1:
        raise ValueError("|eps| < 1 needed")

    # terminal layer a = 0, grid (l, d) with l + d <= N
    M = N
    l = np.arange(M + 1)[:, None]
    d = np.arange(M + 1)[None, :]
    sgn = np.sign(l - d).astype(float)
    prev = {
        "G": sgn.copy(), "G0": sgn.copy(), "C0": np.abs(sgn),
        "S": np.zeros_like(sgn), "W": np.ones_like(sgn),
        "F": np.zeros_like(sgn), "T": np.zeros_like(sgn),
    }
    eta = 0.0
    for a in range(1, N + 1):
        M = N - a
        cur = {k: np.zeros((M + 1, M + 1)) for k in prev}
        for li in range(M + 1):
            dd = np.arange(M - li + 1)
            uL = a * (k0 + k1 * li / N)
            uD = a * (k0 + k1 * dd / N)
            u5 = k2 * li * dd / N
            Z = uL + uD + u5
            qL, qD, qP = uL / Z, uD / Z, u5 / Z
            m = qL - qD
            den = 1.0 + m * eps
            rL, rD, rP = (1 + eps) / den, (1 - eps) / den, 1.0 / den
            var = qL + qD - m * m
            eta = max(eta, float(np.max(eps * eps * var / den ** 2)))

            def tgt(key):
                tl = prev[key][li + 1, dd]          # L made (R1 or R3), a -> a-1
                td = prev[key][li, dd + 1]          # D made (R2 or R4)
                tp = np.zeros(len(dd))              # R5 inside the layer
                if li >= 1:
                    tp[1:] = cur[key][li - 1, dd[1:] - 1]
                return tl, td, tp

            gl, gd, gp = tgt("G")
            cur["G"][li, dd] = qL * rL * gl + qD * rD * gd + qP * rP * gp
            g0l, g0d, g0p = tgt("G0")
            cur["G0"][li, dd] = qL * g0l + qD * g0d + qP * g0p
            cl, cd, cp = tgt("C0")
            cur["C0"][li, dd] = qL * cl + qD * cd + qP * cp
            sl, sd, sp = tgt("S")
            cur["S"][li, dd] = (qL * (1 - m) * g0l + qD * (-1 - m) * g0d + qP * (-m) * g0p
                                + qL * sl + qD * sd + qP * sp)
            wl, wd, wp = tgt("W")
            cur["W"][li, dd] = qL * rL ** 2 * wl + qD * rD ** 2 * wd + qP * rP ** 2 * wp
            fl, fd, fp = tgt("F")
            cur["F"][li, dd] = var + qL * fl + qD * fd + qP * fp
            tl_, td_, tp_ = tgt("T")
            cur["T"][li, dd] = 1.0 + qL * tl_ + qD * td_ + qP * tp_
        prev = cur
    v = {k: float(prev[k][0, 0]) for k in prev}
    return FrankResult(N=N, k0=k0, k1=k1, k2=k2, eps=eps, G=v["G"], S=v["S"], G0=v["G0"],
                       C0=v["C0"], W=v["W"], F=v["F"], steps=v["T"], eta=eta,
                       T_max=t_max(N))


# ---------------------------------------------------------------- reference checks

def _probs(a, l, d, N, k0, k1, k2):
    uL = a * (k0 + k1 * l / N)
    uD = a * (k0 + k1 * d / N)
    u5 = k2 * l * d / N
    Z = uL + uD + u5
    return uL / Z, uD / Z, u5 / Z


def brute_force(N: int, k0: float, k1: float, k2: float, eps: float) -> dict:
    """Enumerate every path (tiny N only): P_eps(L)-P_eps(D), E_0[Lambda^2], C0."""
    out = {"G": 0.0, "W": 0.0, "C0": 0.0, "G0": 0.0}

    def rec(a, l, d, p0, pe, lam):
        if a == 0:
            w = float(np.sign(l - d))
            out["G"] += pe * w
            out["G0"] += p0 * w
            out["W"] += p0 * lam * lam
            out["C0"] += p0 * abs(w)
            return
        qL, qD, qP = _probs(a, l, d, N, k0, k1, k2)
        m = qL - qD
        den = 1 + m * eps
        for q, r, nxt in ((qL, (1 + eps) / den, (a - 1, l + 1, d)),
                          (qD, (1 - eps) / den, (a - 1, l, d + 1)),
                          (qP, 1 / den, (a, l - 1, d - 1))):
            if q > 0:
                rec(*nxt, p0 * q, pe * q * r, lam * r)

    rec(N, 0, 0, 1.0, 1.0, 1.0)
    return out


def gillespie_jump_chain(N: int, k0: float, k1: float, k2: float, eps: float,
                         n_runs: int, seed: int = 0) -> tuple[float, float]:
    """Monte Carlo of the biased jump chain: (P(L) - P(D), its standard error)."""
    rng = np.random.default_rng(seed)
    wins = np.empty(n_runs)
    for i in range(n_runs):
        a, l, d = N, 0, 0
        while a > 0:
            qL, qD, qP = _probs(a, l, d, N, k0, k1, k2)
            pL, pD = qL * (1 + eps), qD * (1 - eps)
            u = rng.random() * (pL + pD + qP)
            if u < pL:
                a, l = a - 1, l + 1
            elif u < pL + pD:
                a, d = a - 1, d + 1
            else:
                l, d = l - 1, d - 1
        wins[i] = np.sign(l - d)
    return float(wins.mean()), float(wins.std(ddof=1) / np.sqrt(n_runs))
