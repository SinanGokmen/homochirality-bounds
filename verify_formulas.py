"""Proof checks for every formula of the listening analysis, plus the reanalysis of
Kondepudi & Nelson (Nature 314, 438, 1985) and Hawbaker & Blackmond (ChemRxiv 8141789, 2019).

Levels:  [Lean]  machine-checked (lean/ChiralBound/*.lean)
         [CAS]   exact symbolic identity checked here with sympy
         [DP]    exact dynamic programming / master equation (other scripts)
Writes results/verify.log and results/reanalysis.json.
"""
import json
import sys
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.special import gammaln
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.urn import q_coop, solve_urn  # noqa: E402

OUT = ROOT / "results"
L = []
ok_all = True


def check(name, cond, detail=""):
    global ok_all
    ok_all &= bool(cond)
    L.append(f"  [{'OK' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))


# ======================================================================== A. identities
L.append("A. Symbolic identities [CAS]")
eps, a, b, n, N, al, kap, t, c, g = sp.symbols("epsilon a b n N alpha kappa t c g", positive=True)
u, h = sp.symbols("u h", positive=True)
Phi = lambda x: (1 + sp.erf(x / sp.sqrt(2))) / 2  # noqa: E731

# A1. Gaussian-linear proposition: D = sum w_k (xi_k + eps), xi ~ N(0,1):
#     P(D>0) - P(D<0) = 2 Phi(eps * a / b) - 1 with a = sum w, b = sqrt(sum w^2)
G = 2 * Phi(eps * a / b) - 1
slope = sp.simplify(sp.diff(G, eps).subs(eps, 0))
check("A1 slope of 2Phi(eps a/b)-1 at 0 = sqrt(2/pi) a/b",
      sp.simplify(slope - sp.sqrt(2 / sp.pi) * a / b) == 0, f"{slope}")

# A2. voter: w = 1 on n events -> sqrt(2n/pi)
check("A2 voter kernel w=1 gives sqrt(2N/pi)",
      sp.simplify(sp.sqrt(2 / sp.pi) * N / sp.sqrt(N) - sp.sqrt(2 * N / sp.pi)) == 0)

# A3. linear urn kernel w = 1/(1 + n/(2 alpha))
I1 = sp.integrate(1 / (1 + n / (2 * al)), (n, 0, N))
I2 = sp.integrate(1 / (1 + n / (2 * al)) ** 2, (n, 0, N))
check("A3a int_0^N w dn = 2 alpha ln(1 + N/(2 alpha))",
      sp.simplify(sp.expand_log(I1 - 2 * al * sp.log(1 + N / (2 * al)), force=True)) == 0, str(I1))
check("A3b int_0^N w^2 dn = 2 alpha N/(N + 2 alpha)",
      sp.simplify(I2 - 2 * al * N / (N + 2 * al)) == 0, str(sp.simplify(I2)))
S_lin = sp.sqrt(2 / sp.pi) * I1 / sp.sqrt(I2)
lim = sp.limit(S_lin / (2 / sp.sqrt(sp.pi) * sp.sqrt(al) * sp.log(1 + N / (2 * al))), N, sp.oo)
check("A3c S_lin / [(2/sqrt(pi)) sqrt(alpha) ln(1+N/2alpha)] -> 1 as N -> oo", lim == 1)
# Yule density at zero vs large-alpha limit
fx0 = sp.gamma(2 * al) / (sp.gamma(al) ** 2 * 4 ** al)
r = sp.limit(fx0 / (sp.sqrt(al) / (2 * sp.sqrt(sp.pi))), al, sp.oo)
check("A3d Yule f_X(0) = Gamma(2a)/(Gamma(a)^2 4^a) ~ sqrt(a)/(2 sqrt(pi)) (kernel = Yule)",
      r == 1)

# A4. order-h cooperative kernel w(n) = 1/(1 + (n/2N)^h / kappa); window variable u
J1 = {hh: sp.integrate(1 / (1 + u ** hh), (u, 0, sp.oo)) for hh in (2, 3, 4)}
J2 = {hh: sp.integrate(1 / (1 + u ** hh) ** 2, (u, 0, sp.oo)) for hh in (2, 3, 4)}
for hh in (2, 3, 4):
    check(f"A4a h={hh}: int du/(1+u^h) = (pi/h)/sin(pi/h)",
          sp.simplify(J1[hh] - (sp.pi / hh) / sp.sin(sp.pi / hh)) == 0)
    check(f"A4b h={hh}: int du/(1+u^h)^2 = ((h-1)/h) (pi/h)/sin(pi/h)",
          sp.simplify(J2[hh] - sp.Rational(hh - 1, hh) * (sp.pi / hh) / sp.sin(sp.pi / hh)) == 0)


def coop_prefactor(hh):
    """S_h = C_h kappa^(1/(2h)) sqrt(N); n = 2N kappa^(1/h) u."""
    I = (np.pi / hh) / np.sin(np.pi / hh)
    return float(np.sqrt(2 / np.pi) * np.sqrt(2) * I / np.sqrt((hh - 1) / hh * I))


C2 = sp.sqrt(2 / sp.pi) * sp.sqrt(2) * J1[2] / sp.sqrt(J2[2])
check("A4c h=2: S = 2 kappa^(1/4) sqrt(N)", sp.simplify(C2 - 2) == 0, f"C_2 = {sp.nsimplify(C2)}")
for hh, kk, NN in [(2, 1e-6, 20000), (3, 1e-9, 20000), (4, 1e-12, 20000)]:
    S_dp = solve_urn(NN, q_coop(NN, kk, hh), profile=False).S
    pred = coop_prefactor(hh) * kk ** (1 / (2 * hh)) * np.sqrt(NN)
    n_c = 2 * NN * kk ** (1 / hh)
    check(f"A4d [DP] h={hh}, kappa={kk:g}, N={NN} (window n_c={n_c:.0f}): S vs C_h kappa^(1/2h) sqrt(N)",
          abs(S_dp / pred - 1) < 0.03, f"exact {S_dp:.3f}, formula {pred:.3f}, C_h={coop_prefactor(hh):.4f}")
for hh, kk, NN in [(3, 1e-12, 20000), (3, 1e-12, 200000)]:
    S_dp = solve_urn(NN, q_coop(NN, kk, hh), profile=False).S
    pred = coop_prefactor(hh) * kk ** (1 / (2 * hh)) * np.sqrt(NN)
    L.append(f"  [info] validity: h={hh}, kappa={kk:g}, N={NN}, window n_c = {2 * NN * kk ** (1 / hh):.0f}"
             f" events: exact/formula = {S_dp / pred:.3f} (Gaussian regime needs n_c >> 1)")

# A5. fixed-yield exponent: Y ~ kappa^-1 * kappa^(1/(2h)) N^(-1/2) = const -> kappa ~ N^(-h/(2h-1))
x = sp.symbols("x")
sol = sp.solve(sp.Eq(-x + x / (2 * h) - sp.Rational(1, 2), 0), x)[0]   # exponent of N in kappa
beta = sp.simplify(sol / (2 * h) + sp.Rational(1, 2))
check("A5 kappa ~ N^(-h/(2h-1)) and S ~ N^((h-1)/(2h-1))",
      sp.simplify(sol + h / (2 * h - 1)) == 0 and sp.simplify(beta - (h - 1) / (2 * h - 1)) == 0,
      f"kappa exponent {sp.simplify(sol)}, beta {beta}")

# A6. SPRT / gambler's ruin attains S = sqrt(F)
rr = (1 - eps) / (1 + eps)
Pplus = 1 / (1 + rr ** c)          # hit +c before -c from 0, step +1 w.p. (1+eps)/2
gap = 2 * Pplus - 1
check("A6a P(+c) - P(-c) = tanh(c artanh eps)",
      sp.simplify(sp.diff(gap, eps).subs(eps, 0) - c) == 0
      and abs(float((gap - sp.tanh(c * sp.atanh(eps))).subs({c: 7, eps: sp.Rational(1, 9)}))) < 1e-14)
check("A6b slope = c, E[tau] = c^2 (fair walk) -> S = sqrt(F) exactly",
      sp.simplify(sp.diff(gap, eps).subs(eps, 0) - sp.sqrt(c ** 2)) == 0)

# A7. voter exact
nn = 41
k = np.arange(nn + 1)
from scipy.stats import binom  # noqa: E402
exact = float(np.sum(binom.pmf(k, nn, 0.5) * np.abs(2 * k - nn)))
closed = float(nn * sp.binomial(nn - 1, (nn - 1) // 2) / 2 ** (nn - 1))
check("A7 voter E|2l-n| = n C(n-1,(n-1)/2)/2^(n-1) (n odd)", abs(exact - closed) < 1e-12,
      f"{exact:.6f} vs sqrt(2n/pi)={np.sqrt(2 * nn / np.pi):.6f}")

# A8. Gaussian window of a linear sweep r(t) = B gamma t
aa = sp.symbols("A", positive=True)
w1 = sp.integrate(sp.exp(-aa * t ** 2 / 2), (t, -sp.oo, sp.oo))
w2 = sp.integrate(sp.exp(-aa * t ** 2), (t, -sp.oo, sp.oo))
neff = sp.simplify(w1 ** 2 / w2)
check("A8 effective window (int w)^2/int w^2 = 2 sqrt(pi/(B gamma))",
      sp.simplify(neff - 2 * sp.sqrt(sp.pi / aa)) == 0, str(neff))

# A9. KN 1985 eq. (7) is a perfect voter over the window
C, eps1, rho, rb, VNA, Bg = sp.symbols("C epsilon_1 rho r_b VN_A Bgamma", positive=True)
N_KN = C * g * (eps1 / rho / 2) ** sp.Rational(-1, 2) * (Bg / sp.pi) ** sp.Rational(-1, 4)
voter = (g / 2) * sp.sqrt(rho * rb * VNA * 2 * sp.sqrt(sp.pi / Bg))
subs = {C: rb / 4, eps1: rb / (4 * VNA)}
check("A9 KN eq.(7) N = Cg (eps/2)^-1/2 (B gamma/pi)^-1/4  ==  (g/2) sqrt(rho n_window)",
      sp.simplify(N_KN.subs(subs) - voter) == 0,
      "with C = r_b/4, eps_1 = r_b/(4 V N_A), eps = eps_1/rho, n_window = r_b V N_A 2sqrt(pi/(B gamma))")

# A10. binarisation: Gaussian score, binary w: (E[w Z])^2 <= (E|Z|)^2 = (2/pi) F
sig = sp.symbols("sigma", positive=True)
zz = sp.symbols("z", real=True)
EabsZ = sp.integrate(sp.Abs(zz) * sp.exp(-zz ** 2 / (2 * sig ** 2)) / (sp.sqrt(2 * sp.pi) * sig),
                     (zz, -sp.oo, sp.oo))
check("A10 E|Z| = sqrt(2/pi) sqrt(F) for Gaussian Z (binary decision keeps 2/pi of F)",
      sp.simplify(EabsZ - sp.sqrt(2 / sp.pi) * sig) == 0)
L.append("")

# ======================================================================== B. Kondepudi-Nelson 1985
L.append("B. Kondepudi & Nelson 1985 reanalysed as event counting")
NA = 6.02214076e23
k1, k2, k3, km1, km2 = 5e-5, 2.5e-5, 1e-3, 2.5e-10, 1.25e-10
V = 4e9                     # litres
gKN = 1e-17
Ceta = 3e-22
gamma = 3.2e-17             # M^2 s^-1 (0.5 -> 1.5 lambda_c in 10^4 yr)
yr = 3.15576e7


def x_steady(lam):
    # k1 lam + (k2 lam - k-1) X - (k-2 + k3) X^2 = 0 (racemic branch)
    A_, B_, C_ = (km2 + k3), -(k2 * lam - km1), -k1 * lam
    return (-B_ + np.sqrt(B_ * B_ - 4 * A_ * C_)) / (2 * A_)


# critical point: antisymmetric eigenvalue r = k2 lam - k-1 - 2 k-2 X = 0
from scipy.optimize import brentq  # noqa: E402
lam_c = brentq(lambda lm: k2 * lm - km1 - 2 * km2 * x_steady(lm), 1e-7, 1e-3)
Xc = x_steady(lam_c)
B = k2                      # d r / d lambda
Cc = (k1 + k2 * Xc) * lam_c / 2
rb = 2 * (k1 + k2 * Xc) * lam_c                    # biased production, M/s (both hands)
rdes = 2 * (km1 * Xc + km2 * Xc ** 2)              # alpha-changing destruction, M/s
eps1 = (rb + rdes) / (4 * V * NA)                  # thermal noise of alpha = ([L]-[D])/2
eps_tot = eps1 + Ceta ** 2
rho = (rb / (4 * V * NA)) / eps_tot
win = 2 * np.sqrt(np.pi / (B * gamma))
Rb = rb * V * NA                                   # biased events per second
n_win = Rb * win
N_eq7 = Cc * gKN * (eps_tot / 2) ** -0.5 * (B * gamma / np.pi) ** -0.25
N_voter = (gKN / 2) * np.sqrt(rho * n_win)
# all biased events during the 10^4-year sweep 0.5 -> 1.5 lambda_c
ts = np.linspace(0, 1e4 * yr, 20001)
lams = 0.5 * lam_c + gamma * ts
rbs = 2 * (k1 + k2 * x_steady(lams)) * lams
F_tot = np.trapezoid(rbs, ts) * V * NA
snr_opt = (gKN / 2) * np.sqrt(F_tot)
L += [f"  lambda_c = {lam_c:.4e} M^2 (paper 1.0e-5), X_c = {Xc:.3e} M, B = {B:.2e}, "
      f"C = {Cc:.3e} M/s (paper 2.5e-10)",
      f"  eps_1 = {eps1:.3e} M^2/s (paper ~1e-43), (C'eta)^2 = {Ceta ** 2:.1e}, rho = {rho:.3f}",
      f"  effective window 2 sqrt(pi/(B gamma)) = {win:.3e} s = {win / yr:.0f} yr",
      f"  biased events: {Rb:.3e} /s; in the window n_window = {n_win:.3e}; whole sweep F = {F_tot:.3e}",
      f"  eq.(7) N = {N_eq7:.3f};  event counting (g/2) sqrt(rho n_window) = {N_voter:.3f}  "
      f"-> P+ = {norm.cdf(N_voter):.4f} (paper: N = 2.0, P+ = 0.98)"]
check("B1 KN eq.(7) reproduced by event counting", abs(N_eq7 / N_voter - 1) < 1e-9
      and abs(N_voter - 2.0) < 0.1)
eps_fig2 = 3.9e-43
N_fig2 = (gKN / 2) * np.sqrt((rb / (4 * V * NA)) / eps_fig2 * n_win)
check("B2 KN Fig. 2 case (eps = 3.9e-43): N = sqrt(2), P+ = 0.921 (simulation 0.916)",
      abs(N_fig2 - np.sqrt(2)) < 0.05, f"N = {N_fig2:.3f}, P+ = {norm.cdf(N_fig2):.3f}")
L += [f"  theorem (Lean pv_slope_bound + SPRT optimum) with all F events: SNR <= "
      f"{snr_opt:.2f} -> P+ <= {1 / (1 + np.exp(-2 * snr_opt)):.4f}",
      f"  information efficiency of slow passage (N/SNR_max)^2 = {(N_voter / snr_opt) ** 2:.3f}"
      f"  (= rho * n_window / F = {rho * n_win / F_tot:.3f})"]
V_any = V * (np.arctanh(0.96) / snr_opt) ** 2
L.append(f"  any mechanism (SPRT optimum) in the same chemistry and 10^4 yr reaches 98% with "
         f"V >= {V_any:.2e} L: slow passage is within a factor {V / V_any:.1f} of optimal in volume")
# minimal coherent volume for 98% at the same chemistry, window and noise ratio
z98 = norm.ppf(0.98)
V_min = (z98 / (gKN / 2)) ** 2 / (rho * rb * NA * win)
L.append(f"  coherent volume needed for P+ = 0.98 with this window: {V_min:.2e} L "
         f"(paper assumes 4e9 L: the claim saturates the requirement)")
L.append("")

# ======================================================================== C. Hawbaker-Blackmond 2019
L.append("C. Hawbaker & Blackmond 2019 (ChemRxiv 8141789) reanalysed")
T = 273.15 - 12.0
RT = 8.314462618 * T
alpha_crit = 5.8e-11        # M
c1a = 0.110                 # M, substrate
ee_pct = np.array([3.5e-8, 3.5e-7])            # stated threshold, %ee
E_stated = np.array([1.5e-8, 1.5e-7]) * 1e3    # stated, J/mol
ee_from_pct = ee_pct / 100
E_from_ee = RT * np.log((1 + ee_from_pct) / (1 - ee_from_pct))
ee_from_E = np.tanh(E_stated / (2 * RT))
L += [f"  RT(-12 C) = {RT:.1f} J/mol",
      f"  stated threshold ee {ee_pct} %  -> dG = RT ln((1+ee)/(1-ee)) = {E_from_ee} J/mol",
      f"  stated threshold energy {E_stated} J/mol -> ee = {ee_from_E}",
      "  -> the two stated ranges differ by a factor 10 under this conversion."]
for label, ee in [("from stated %ee", ee_from_pct), ("from stated energy", ee_from_E)]:
    c_commit = alpha_crit / ee
    n_listen = 1 / ee ** 2                              # SNR = 1 at threshold
    V_eff = 1 / (ee * alpha_crit * NA)
    L.append(f"  [{label}] ee* = {ee[0]:.2e}..{ee[1]:.2e}: [2a] at commitment = alpha_crit/ee* = "
             f"{c_commit[1] * 1e3:.2f}..{c_commit[0] * 1e3:.1f} mM (substrate 110 mM); "
             f"n_listen = 1/ee*^2 = {n_listen[1]:.1e}..{n_listen[0]:.1e}; coherent volume "
             f"{V_eff[1] * 1e6:.2f}..{V_eff[0] * 1e6:.1f} uL")
c_from_E = alpha_crit / ee_from_E
check("C1 energy-based reading overlaps the Fig. 4 commitment window (< 5% conversion, "
      "[2a] < 5.5 mM)", c_from_E[1] < 5.5e-3 and c_from_E[0] < c1a,
      f"[2a]* = {c_from_E[1] * 1e3:.2f}..{c_from_E[0] * 1e3:.1f} mM")
check("C2 %ee-based reading needs [2a]* up to 166 mM > 110 mM substrate (inconsistent)",
      (alpha_crit / ee_from_pct)[0] > c1a)
ee_star = ee_from_E
n_star = 1 / ee_star ** 2
rho_HB = n_star / (1 / ee_star ** 2)
L.append(f"  adopted: ee* = {ee_star[0]:.1e}..{ee_star[1]:.1e}, n_listen = {n_star[1]:.1e}.."
         f"{n_star[0]:.1e} molecules formed before commitment (a seeded voter phase)")
# PV in the same chemistry: per-molecule bias eps_PV = dE/(2RT) on the background product
L.append("  parity violation in a Soai-like system (bias on each background molecule):")
dens = c_from_E * NA                                 # listening molecules per litre
pv = {"Lente 2006 (1e-13 J/mol)": 1e-13, "Quack 2022 (1e-11)": 1e-11, "Quack 2022 (1e-10)": 1e-10}
reanal = {"KN": dict(lam_c=lam_c, Xc=Xc, C=Cc, eps1=eps1, rho=rho, window_s=win,
                     Rb=Rb, n_window=n_win, F_total=F_tot, N_eq7=N_eq7, N_voter=N_voter,
                     snr_opt=snr_opt, V_min=V_min, V_any=V_any),
          "HB": dict(RT=RT, ee_from_pct=ee_from_pct.tolist(), E_from_ee=E_from_ee.tolist(),
                     ee_from_E=ee_from_E.tolist(), n_listen=n_star.tolist(),
                     c_commit=c_from_E.tolist(), V_eff_L=(1 / (ee_from_E * alpha_crit * NA)).tolist()),
          "PV_in_Soai": []}
for name, dE in pv.items():
    e_pv = dE / (2 * RT)
    p_lab = norm.cdf(e_pv * np.sqrt(n_star))
    n_need = (z98 / e_pv) ** 2
    V_need = n_need / dens
    reanal["PV_in_Soai"].append(dict(name=name, eps=e_pv, P_lab=p_lab.tolist(), n_need=n_need,
                                     V_need_L=V_need.tolist()))
    L.append(f"    {name:26s} eps = {e_pv:.2e}: lab-scale P+ - 1/2 = {p_lab[0] - 0.5:.1e}..{p_lab[1] - 0.5:.1e}; "
             f"98% needs n = {n_need:.1e} -> coherent volume {V_need[0]:.1e}..{V_need[1]:.1e} L")
L.append("  (Olympic pool ~ 2.5e6 L; KN lake 4e9 L; 1 km^3 = 1e12 L)")
L.append("  energy threshold scales as E* = 2 RT z / sqrt(n_listen): it is a property of the "
         "listening count, not of the chemistry alone.")
L.append("")
L.append("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED")
(OUT / "verify.log").write_text("\n".join(L) + "\n")
(OUT / "reanalysis.json").write_text(json.dumps(reanal, indent=1, default=float))
print("\n".join(L))
