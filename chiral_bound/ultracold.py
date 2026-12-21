"""Stochastic audit of the ultracold PV-amplification proposal.

Martinez-Gil, Barguen~o, Miret-Artes, Phys. Rev. Research (2026), arXiv:2606.08717.
Their model (Eqs. 24-28) is a set of deterministic rate equations:
  formation   N_T -> L (prob P_L = 1/2 + eps/Gamma) or R, rate Omega per N_T
  conversion  L <-> R with rates delta*exp(-/+ u),  u = eps_eff/kT,
              eps_eff = eps + Lambda/2 * (N_L - N_R)/N0           (BEC mean field, Eq. 21)
Energies are given in Hz; we use E = h*f, so kT/h = 20.84 Hz at 1 nK.

Sign: Eqs. (27)-(28) as printed give K_LR = delta*exp(+eps_eff/kT), which makes the mean-field
term RESTORING (more L -> faster L->R) and the thermal bias oppose the formation bias. That
cannot produce the complete ee shown in their figures, so we use the self-reinforcing sign
(favoured hand L for eps > 0) that reproduces them; `sign=-1` gives the literal reading.

What we add: intrinsic counting noise. x = N_L - N_R is a jump process (formation +-1,
conversion +-2); its master equation is pentadiagonal, solved implicitly (backward Euler,
banded solver). M(t) = N0(1 - exp(-Omega t)) is taken deterministic (error O(1/sqrt M)).
Outputs P(favoured hand wins) and the run-averaged ee, versus eps and N0.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import solve_banded

KB_OVER_H = 1.380649e-23 / 6.62607015e-34          # Hz per K


def kT_hz(T):
    return KB_OVER_H * T


def det_ee(eps, delta, lam, Gamma=3500.0, Omega=100.0, T=1e-9, tf=0.1, sign=+1, x0=0.0):
    """Deterministic rate equations (their model). Returns ee(tf)."""
    kT = kT_hz(T)
    PL = 0.5 + eps / Gamma
    PR = 1.0 - PL

    def f(t, y):
        nT, nL, nR = y
        u = sign * (eps + 0.5 * lam * (nL - nR)) / kT
        kLR, kRL = delta * np.exp(-u), delta * np.exp(u)
        return [-Omega * nT, Omega * PL * nT - kLR * nL + kRL * nR,
                Omega * PR * nT + kLR * nL - kRL * nR]

    sol = solve_ivp(f, (0, tf), [1.0, x0, 0.0], method="Radau", rtol=1e-9, atol=1e-13)
    nT, nL, nR = sol.y[:, -1]
    return (nL - nR) / (nL + nR)


def me_select(N0, eps, delta, lam, Gamma=3500.0, Omega=100.0, T=1e-9, tf=0.1, dt=2e-5,
              return_p=False, t_switch=None, dt_late=None):
    """Master equation for x = N_L - N_R with intrinsic noise.

    Returns (P_win, mean_ee, mean_abs_ee): P(x > 0) + P(x = 0)/2 at tf, E[x/M], E[|x|/M].
    Optional coarser step dt_late after t_switch (formation over, dynamics slow).
    """
    kT = kT_hz(T)
    PL = 0.5 + eps / Gamma
    PR = 1.0 - PL
    x = np.arange(-N0, N0 + 1, dtype=float)
    n = x.size
    p = np.zeros(n)
    p[N0] = 1.0
    u = (eps + 0.5 * lam * x / N0) / kT
    eu, emu = np.exp(u), np.exp(-u)
    ab = np.zeros((5, n))
    if t_switch is None:
        times = dt * np.arange(1, int(round(tf / dt)) + 1)
    else:
        t1 = dt * np.arange(1, int(round(t_switch / dt)) + 1)
        t2 = t1[-1] + dt_late * np.arange(1, int(round((tf - t1[-1]) / dt_late)) + 1)
        times = np.concatenate([t1, t2])
    tprev = 0.0
    for t in times:
        dt = t - tprev
        tprev = t
        NT = N0 * np.exp(-Omega * t)
        M = N0 - NT
        NL = np.clip(0.5 * (M + x), 0.0, None)
        NR = np.clip(0.5 * (M - x), 0.0, None)
        dn2 = delta * emu * NL          # x -> x-2  (L -> R)
        up2 = delta * eu * NR           # x -> x+2  (R -> L)
        up1 = np.full(n, Omega * NT * PL)
        dn1 = np.full(n, Omega * NT * PR)
        dn2[:2] = 0.0; dn1[:1] = 0.0; up2[-2:] = 0.0; up1[-1:] = 0.0
        out = dn2 + up2 + up1 + dn1
        ab[:] = 0.0
        ab[2] = 1.0 + dt * out
        ab[4, :-2] = -dt * up2[:-2]     # A[j+2, j]
        ab[3, :-1] = -dt * up1[:-1]     # A[j+1, j]
        ab[1, 1:] = -dt * dn1[1:]       # A[j-1, j]
        ab[0, 2:] = -dt * dn2[2:]       # A[j-2, j]
        p = solve_banded((2, 2), ab, p, check_finite=False)
        p = np.clip(p, 0.0, None)
        p /= p.sum()
    M = N0 * (1.0 - np.exp(-Omega * tf))
    pwin = p[x > 0].sum() + 0.5 * p[x == 0].sum()
    ee = x / M
    out = (pwin, float((p * ee).sum()), float((p * np.abs(ee)).sum()))
    return (out, x, p) if return_p else out


def gillespie_pwin(N0, eps, delta, lam, runs, Gamma=3500.0, Omega=100.0, T=1e-9, tf=0.1,
                   seed=0):
    """Exact stochastic simulation (formation also stochastic), to validate me_select."""
    rng = np.random.default_rng(seed)
    kT = kT_hz(T)
    PL = 0.5 + eps / Gamma
    wins = 0.0
    for _ in range(runs):
        nT, nL, nR, t = N0, 0, 0, 0.0
        while True:
            u = (eps + 0.5 * lam * (nL - nR) / N0) / kT
            a1 = Omega * nT
            a2 = delta * np.exp(-u) * nL
            a3 = delta * np.exp(u) * nR
            a0 = a1 + a2 + a3
            t += rng.exponential(1.0 / a0)
            if t > tf:
                break
            r = rng.random() * a0
            if r < a1:
                nT -= 1
                if rng.random() < PL:
                    nL += 1
                else:
                    nR += 1
            elif r < a1 + a2:
                nL -= 1; nR += 1
            else:
                nR -= 1; nL += 1
        wins += 1.0 if nL > nR else (0.5 if nL == nR else 0.0)
    return wins / runs


def cw_freeze_theory(N0, eps, delta, lam, Omega=100.0, T=1e-9):
    """Quasi-static Curie-Weiss estimate of P(win).

    Formed molecules = M spins with field h = eps/kT and coupling J_eff = (lam/2kT)(M/N0);
    order appears at M_c = N0/J. The well weights freeze when the barrier
    M*3(J_eff-1)^2/4 reaches B* = ln(delta_eff * t_sweep); then log(P+/P-) = 2 M h m*.
    """
    kT = kT_hz(T)
    h = eps / kT
    J = lam / (2 * kT)
    if J <= 1:
        return np.nan
    Mc = N0 / J
    # sweep: dJ_eff/dt = J*Omega*N_T/N0 at M_c ; time to cross a barrier window
    tsweep = 1.0 / (Omega * (1 - 1 / J))
    Bstar = max(np.log(delta * tsweep), 1.0)
    Jm1 = np.sqrt(4 * Bstar / (3 * Mc))
    mstar = np.sqrt(3 * Jm1)
    z = 2 * Mc * h * mstar
    return 1.0 / (1.0 + np.exp(-z))
