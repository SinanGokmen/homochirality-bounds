"""Closed chiral mechanisms on the (a, l, d) DAG: exact sensitivity, Fisher information,
listening profile, and the score decomposition.

Any closed mechanism in which
    * a chiral event turns one achiral A into L or D   (a -> a-1, l or d -> +1)
    * an achiral event removes one L and one D          (l, d -> -1, a unchanged)
has a DAG embedded jump chain (3a + l + d drops by 2 each step). The chemistry enters only
through the propensities uL(a,l,d), uD(a,l,d) = uL(a,d,l), u5(a,l,d) = u5(a,d,l).
The parity-violating bias multiplies uL by (1+eps) and uD by (1-eps).

Score decomposition at eps = 0. Z = sum_k xi_k with xi_k = s_k - m_k is the path score,
and w = sign(l - d) at a = 0 is the winner. Then
    S = E0[w Z] <= E0|Z| <= sqrt(E0 Z^2) = sqrt(F) <= sqrt(E0[# chiral events]).
The efficiency S/sqrt(N) factors into
    intake    sqrt(F/N)      how much of the bias information enters at all
    shape     E0|Z|/sqrt(F)  sqrt(2/pi) for a Gaussian score, 1 for |Z| = const
    alignment S/E0|Z|        1 iff the winner is sign(Z) (Neyman-Pearson optimal)
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable

import numpy as np

Prop = Callable[[int, int, np.ndarray], tuple[np.ndarray, np.ndarray, np.ndarray]]


# ------------------------------------------------------------------ mechanisms

def frank(N: int, k0: float, k1: float, k2: float, order: int = 1) -> Prop:
    """Frank model; order 1 = A+L->2L, order 2 = A+2L->3L (cooperative)."""
    def ff(x):  # falling factorial x(x-1).../N^order
        out = np.ones_like(x, dtype=float)
        for j in range(order):
            out = out * np.maximum(x - j, 0) / N
        return out

    def prop(a, li, dd):
        li_arr = np.full(len(dd), li, dtype=float)
        uL = a * (k0 + k1 * ff(li_arr))
        uD = a * (k0 + k1 * ff(dd.astype(float)))
        u5 = k2 * li * dd / N
        return uL, uD, u5
    prop.name = f"frank(order={order},k0={k0},k1={k1},k2={k2})"
    return prop


def threshold(N: int, c: int, K: float = 1e9) -> Prop:
    """Fair coin flips until |l - d| >= c, then the leader is copied (rate K)."""
    def prop(a, li, dd):
        diff = li - dd
        uL = a * (1.0 + K * (diff >= c))
        uD = a * (1.0 + K * (-diff >= c))
        return uL, uD, np.zeros(len(dd))
    prop.name = f"threshold(c={c})"
    return prop


# ------------------------------------------------------------------ exact DP

@dataclass
class MechResult:
    N: int
    S: float
    F: float
    C0: float
    G: float
    steps: float
    ee: float                                # E0 |ee| when the last A is used (amplification)
    Y: float                                 # homochiral yield E0|l - d|/N (R5 keeps l - d)
    prof_S: np.ndarray = field(repr=False)   # contribution to S of chiral event j = 1..N
    prof_F: np.ndarray = field(repr=False)   # contribution to F of chiral event j

    @property
    def intake(self):
        return np.sqrt(self.F / self.N)

    @property
    def use(self):
        return self.S / np.sqrt(self.F) if self.F > 0 else np.nan


def _layer_probs(prop, a, li, dd):
    uL, uD, u5 = prop(a, li, dd)
    Z = uL + uD + u5
    return uL / Z, uD / Z, u5 / Z


def analyze(N: int, prop: Prop, eps: float = 0.0, profile: bool = True) -> MechResult:
    """Backward DP for G (at eps), S, F, C0, steps; forward pass for the listening profile."""
    l = np.arange(N + 1)[:, None]
    d = np.arange(N + 1)[None, :]
    sgn = np.sign(l - d).astype(float)
    ee = np.abs(l - d) / np.maximum(l + d, 1)
    prev = {"G": sgn.copy(), "G0": sgn.copy(), "C0": np.abs(sgn), "S": np.zeros_like(sgn),
            "F": np.zeros_like(sgn), "T": np.zeros_like(sgn), "EE": ee.astype(float),
            "Y": np.abs(l - d) / N + 0.0 * sgn}
    G0_layers = {0: prev["G0"]}
    for a in range(1, N + 1):
        M = N - a
        cur = {k: np.zeros((M + 1, M + 1)) for k in prev}
        for li in range(M + 1):
            dd = np.arange(M - li + 1)
            qL, qD, qP = _layer_probs(prop, a, li, dd)
            m = qL - qD
            den = 1.0 + m * eps
            rL, rD, rP = (1 + eps) / den, (1 - eps) / den, 1.0 / den
            var = qL + qD - m * m

            def tgt(key):
                tl = prev[key][li + 1, dd]
                td = prev[key][li, dd + 1]
                tp = np.zeros(len(dd))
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
            fl, fd, fp = tgt("F")
            cur["F"][li, dd] = var + qL * fl + qD * fd + qP * fp
            y1, y2, y3 = tgt("Y")
            cur["Y"][li, dd] = qL * y1 + qD * y2 + qP * y3
            e1, e2, e3 = tgt("EE")
            cur["EE"][li, dd] = qL * e1 + qD * e2 + qP * e3
            t1, t2, t3 = tgt("T")
            cur["T"][li, dd] = 1.0 + qL * t1 + qD * t2 + qP * t3
        prev = cur
        if profile:
            G0_layers[a] = cur["G0"]
    v = {k: float(prev[k][0, 0]) for k in prev}
    prof_S = np.zeros(N)
    prof_F = np.zeros(N)
    if profile:
        pi = np.zeros((1, 1))
        pi[0, 0] = 1.0
        for a in range(N, 0, -1):
            M = N - a
            G0c, G0n = G0_layers[a], G0_layers[a - 1]
            nxt = np.zeros((M + 2, M + 2))
            for li in range(M, -1, -1):
                dd = np.arange(M - li + 1)
                qL, qD, qP = _layer_probs(prop, a, li, dd)
                m = qL - qD
                var = qL + qD - m * m
                p = pi[li, dd]
                gp = np.zeros(len(dd))
                if li >= 1:
                    gp[1:] = G0c[li - 1, dd[1:] - 1]
                    pi[li - 1, dd[1:] - 1] += p[1:] * qP[1:]
                c = qL * (1 - m) * G0n[li + 1, dd] + qD * (-1 - m) * G0n[li, dd + 1] \
                    + qP * (-m) * gp
                j = N - a          # 0-based index of this chiral event
                prof_S[j] += float(np.sum(p * c))
                prof_F[j] += float(np.sum(p * var))
                nxt[li + 1, dd] += p * qL
                nxt[li, dd + 1] += p * qD
            pi = nxt
    return MechResult(N=N, S=v["S"], F=v["F"], C0=v["C0"], G=v["G"], steps=v["T"], ee=v["EE"], Y=v["Y"],
                      prof_S=prof_S, prof_F=prof_F)


# ------------------------------------------------------------------ Monte Carlo of the score

def score_mc(N: int, prop: Prop, n_runs: int = 100_000, seed: int = 0) -> dict:
    """Simulate the eps = 0 jump chain for many runs at once; return E|Z|, E[wZ], E Z^2."""
    rng = np.random.default_rng(seed)
    a = np.full(n_runs, N)
    l = np.zeros(n_runs, dtype=np.int64)
    d = np.zeros(n_runs, dtype=np.int64)
    Z = np.zeros(n_runs)
    live = a > 0
    while live.any():
        idx = np.nonzero(live)[0]
        uL, uD, u5 = _prop_vec(prop, a[idx], l[idx], d[idx])
        Zt = uL + uD + u5
        qL, qD, qP = uL / Zt, uD / Zt, u5 / Zt
        m = qL - qD
        u = rng.random(len(idx))
        isL = u < qL
        isD = (~isL) & (u < qL + qD)
        isP = ~(isL | isD)
        Z[idx] += np.where(isL, 1 - m, np.where(isD, -1 - m, -m))
        a[idx] -= (isL | isD)
        l[idx] += isL.astype(np.int64) - isP
        d[idx] += isD.astype(np.int64) - isP
        live = a > 0
    w = np.sign(l - d)
    return dict(EabsZ=float(np.mean(np.abs(Z))), EwZ=float(np.mean(w * Z)),
                EZ2=float(np.mean(Z * Z)),
                se_wZ=float(np.std(w * Z) / np.sqrt(n_runs)),
                se_absZ=float(np.std(np.abs(Z)) / np.sqrt(n_runs)))


def _prop_vec(prop, a, l, d):
    """Evaluate a row-wise propensity function on arbitrary (a, l, d) vectors."""
    uL = np.empty(len(a)); uD = np.empty(len(a)); u5 = np.empty(len(a))
    keys = a * (10 ** 6) + l
    order = np.argsort(keys, kind="stable")
    ks = keys[order]
    bounds = np.flatnonzero(np.diff(ks)) + 1
    for grp in np.split(order, bounds):
        aa, ll = int(a[grp[0]]), int(l[grp[0]])
        x, y, z = prop(aa, ll, d[grp])
        uL[grp], uD[grp], u5[grp] = x, y, z
    return uL, uD, u5
