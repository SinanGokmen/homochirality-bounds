"""Rival chiral biases: when does a truly chiral environment mask parity violation? (Rival.lean)

PV biases every chiral event by eps. A rival bias eta (circularly polarized light, a chiral
mineral face, a magnetized surface, a delivered enantiomeric excess) adds to it. The rival's
sign is random across domains (or histories). Two kinds:

    fluctuating : changes sign many times during the window (dawn/dusk CPL, thermal noise).
                  It averages out and only lowers the listening efficiency (KN rho).
    persistent  : keeps its sign over the window (a crystal face, a magnetized deposit, the
                  CPL of one star-forming region). It does not average out with listening.

Lean (Rival.lean, masking_bound): for any monotone decision, a rival with density <= M caps the
PV selection at 2 eps M, however many events the domain listens to.

Gaussian model. A domain listening to n effective events decides by the sign of its excess:
P(L | b) = Phi(sqrt(n) b) with b = eps + eta, eta ~ N(0, s^2). Then

    P(L) - P(D) = 2 Phi(eps / sqrt(1/n + s^2)) - 1   ->   2 Phi(eps / s) - 1 <= sqrt(2/pi) eps / s.

Listening saturates at n ~ 1/s^2: past that point the rival, not the counting noise, decides.

Averaging. A persistent rival made of independent patches (crystal faces, deposits, episodes)
with event shares w_j enters with its own listening number M = (sum w)^2 / sum w^2:
s_eff^2 = s_common^2 + s_local^2 / M.
"""
from __future__ import annotations

from math import atanh, erf, pi, sqrt

import numpy as np
from scipy import integrate
from scipy.special import ndtr, ndtri
from scipy.stats import binom

from chiral_bound.aggregation import eps_from_pved


def masking_ceiling(eps: float, fmax: float) -> float:
    """Lean masking_bound: PV selection <= 2 eps fmax for any monotone decision."""
    return 2 * eps * fmax


def gauss_ceiling(eps: float, s: float) -> float:
    """Lean gauss_masking: 2 eps / (s sqrt(2 pi))."""
    return 2 * eps / (s * sqrt(2 * pi))


def gauss_selection(eps: float, s: float, n: float = np.inf) -> float:
    """P(L) - P(D) for a domain listening to n events under a Gaussian persistent rival."""
    var = (0.0 if np.isinf(n) else 1.0 / n) + s * s
    if var == 0:
        return 1.0 if eps > 0 else 0.0
    return float(erf(eps / sqrt(2 * var)))


def selection_numeric(eps: float, pdf, g, lo: float, hi: float) -> float:
    """E[g(eta + eps)] - E[g(eta)] by quadrature (rival density pdf on [lo, hi])."""
    f1 = integrate.quad(lambda x: g(x + eps) * pdf(x), lo, hi, limit=400, points=[-eps, 0.0])[0]
    f0 = integrate.quad(lambda x: g(x) * pdf(x), lo, hi, limit=400, points=[-eps, 0.0])[0]
    return f1 - f0


def mc_domain(rng, eps: float, s: float, n: int, trials: int = 200_000) -> float:
    """Monte Carlo: Gaussian rival per domain, n binomial events, decision = sign of excess."""
    eta = rng.normal(0, s, trials)
    p = 0.5 * (1 + np.tanh(eps + eta))
    k = rng.binomial(n, p)
    d = np.sign(2 * k - n)
    d = np.where(d == 0, np.where(rng.random(trials) < 0.5, 1.0, -1.0), d)
    return float(d.mean())


def patches_listening(w) -> float:
    """Effective number of independent rival patches, (sum w)^2 / sum w^2."""
    w = np.asarray(w, float)
    return float(w.sum() ** 2 / (w * w).sum())


def s_effective(s_local: float, M: float, s_common: float = 0.0) -> float:
    return sqrt(s_common ** 2 + s_local ** 2 / M)


def required_patches(eps: float, s_local: float, delta: float) -> float:
    """Independent patches needed so that an infinitely listening domain reaches selection delta
    (no common rival): s_local / sqrt(M) <= eps / z_delta."""
    z = float(ndtri((1 + delta) / 2))
    return (z * s_local / eps) ** 2


def max_fraction(eps: float, x_rival: float, delta: float) -> float:
    """Largest share of events a single persistent random-sign rival patch may touch with
    per-event bias x_rival, so that PV can still reach selection delta."""
    z = float(ndtri((1 + delta) / 2))
    return eps / (z * x_rival)


def global_vote(eps: float, s_common: float, s_local: float, n: float, K: int) -> float:
    """Global majority of K domains. Each domain: n events, its own local rival (spread s_local),
    and a common rival shared by all (spread s_common). Exact in the Gaussian model."""
    sig = sqrt((0.0 if np.isinf(n) else 1.0 / n) + s_local ** 2)

    def h(u):  # global selection given common bias u (odd, monotone)
        p = ndtr(u / sig) if sig > 0 else float(u > 0)
        if K == 1:
            return 2 * p - 1
        return 2 * binom.sf(K // 2, K, p) - 1

    if s_common == 0:
        return float(h(eps))
    # E[h(eps + eta_c)] = int_0^inf h(u) [phi(u - eps) - phi(u + eps)] du  (h odd)
    phi = lambda x: np.exp(-0.5 * (x / s_common) ** 2) / (s_common * sqrt(2 * pi))  # noqa: E731
    top = 12 * s_common + 12 * sig + eps
    knots = sorted({sig / sqrt(K), sig, s_common, eps})
    val = integrate.quad(lambda u: h(u) * (phi(u - eps) - phi(u + eps)), 0, top,
                         limit=800, points=[k for k in knots if 0 < k < top])[0]
    return float(val)


def tie_selection(M: int) -> float:
    """Persistent rival from M patches of exactly equal strength and random sign: PV decides only
    exact ties (an atom of the rival law), selection = P(tie). Shows why the Lean bound needs a
    density: without one, a coincidence at the 1e-17 level would be required."""
    if M % 2:
        return 0.0
    return float(binom.pmf(M // 2, M, 0.5))


# ----------------------------------------------------------------------------------------------
# Rival catalogue: per-event bias on the events the rival touches, x = atanh(asymmetry).
# Orders of magnitude from the cited measurements; sign structure decides how it averages.
# ----------------------------------------------------------------------------------------------
CATALOGUE = [
    dict(name="CPL, alacakaranlık gökyüzü", x=1e-3 * 0.03 / 2, kind="fluctuating",
         note="P_c ~ 1e-3 (Angel+ 1972, görünür; UV için üst tahmin), g ~ 0.03 (lösin, 210-220 nm); şafak/gün batımı zıt işaret",
         src="Nature 238, 389 (1972)"),
    dict(name="CPL, yıldız oluşum bölgesi", x=0.17 * 0.03 / 2, kind="common",
         note="P_c <= 0.17 (OMC-1, Chrysostomou+ 2000, IR), g ~ 0.03; tek işaret bütün diske",
         src="Bailey+ Science 1998; Chrysostomou+ MNRAS 2000"),
    dict(name="Kiral kalsit yüzü (adsorpsiyon)", x=atanh(0.10), kind="local",
         note="~%10 fazlalık yüz başına (Hazen+ 2001); her kristalde iki el, kuvarsta L ≈ R",
         src="PNAS 98, 5487 (2001); Frondel 1978"),
    dict(name="Manyetit CISS (kristallenme)", x=atanh(0.60), kind="common",
         note="~%60 ee tek turda (Ozturk+ 2023); işaret mıknatıslanma yönüyle, bölgesel olabilir",
         src="Sci Adv 9, eadg8274 (2023)"),
    dict(name="Meteoritik izovalin", x=atanh(0.185), kind="common",
         note="L-ee %18.5 (Murchison, Glavin–Dworkin 2009); tek işaret, gelen moleküller",
         src="PNAS 106, 5487 (2009)"),
    dict(name="β elektronları (Vester–Ulbricht)", x=3e-4, kind="pv",
         note="asimetri ~3e-4 (bromokamfor DEA, %30 polarizasyon; Dreiling–Gay 2014); işaret PV'nin",
         src="PRL 113, 118103 (2014)"),
]


def catalogue_table(dE: float = 1e-13, delta: float = 0.96):
    eps = eps_from_pved(dE)
    rows = []
    for c in CATALOGUE:
        rows.append(dict(c, eps=eps, gap=c["x"] / eps,
                         phi_max=max_fraction(eps, c["x"], delta),
                         M_needed=required_patches(eps, c["x"], delta)))
    return rows
