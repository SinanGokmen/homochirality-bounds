import Mathlib

/-!
# Kondepudi–Nelson (1985), eq. (7), is event counting

KN give the selection parameter of their slowly swept lake as
`N = C g (ε/2)^(-1/2) (Bγ/π)^(-1/4)`, with `C = r_b/4` and (in our reading of their noise term)
`ε = ε₁/ρ`, `ε₁ = r_b/(4 V N_A)`. Here `g` is the per-event bias, `r_b` the chiral event rate per
volume, `V N_A` the number of molecules per mole of lake, `Bγ` the sweep curvature and `ρ` the
chiral share of the noise.

`kn_eq7_is_event_counting` proves the exact identity
`N = (g/2) · √(ρ · n_window)`, `n_window = r_b V N_A · 2√(π/(Bγ))`:
KN's eq. (7) is a perfect voter over the chiral events of a window of length `2√(π/(Bγ))`.
-/

open Real

namespace ChiralBound

/-- KN 1985 eq. (7) with `C = r_b/4`, `ε = ε₁/ρ`, `ε₁ = r_b/(4 V N_A)`. -/
noncomputable def knN (rb VNA ρ g Bγ : ℝ) : ℝ :=
  rb / 4 * g * (rb / (4 * VNA) / ρ / 2) ^ (-(1 / 2 : ℝ)) * (Bγ / π) ^ (-(1 / 4 : ℝ))

/-- Number of chiral events in the listening window. -/
noncomputable def nWindow (rb VNA Bγ : ℝ) : ℝ := rb * VNA * (2 * Real.sqrt (π / Bγ))

/-- **KN eq. (7) = `(g/2) √(ρ n_window)`.** -/
theorem kn_eq7_is_event_counting (rb VNA ρ g Bγ : ℝ) (hrb : 0 < rb) (hV : 0 < VNA)
    (hρ : 0 < ρ) (hB : 0 < Bγ) :
    knN rb VNA ρ g Bγ = g / 2 * Real.sqrt (ρ * nWindow rb VNA Bγ) := by
  have hq : 0 ≤ Real.sqrt (π / Bγ) := Real.sqrt_nonneg _
  have h1 : (rb / (4 * VNA) / ρ / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (8 * VNA * ρ / rb) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  have h2 : (Bγ / π) ^ (-(1 / 4 : ℝ)) = Real.sqrt (Real.sqrt (π / Bγ)) := by
    rw [Real.rpow_neg (by positivity), show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, ← Real.sqrt_inv, inv_div]
  have h3 : rb / 4 * Real.sqrt (8 * VNA * ρ / rb) = 1 / 2 * Real.sqrt (2 * rb * VNA * ρ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ rb / 4), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have h4 : Real.sqrt (ρ * nWindow rb VNA Bγ)
      = Real.sqrt (2 * rb * VNA * ρ) * Real.sqrt (Real.sqrt (π / Bγ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    unfold nWindow
    ring
  unfold knN
  rw [h1, h2, h4]
  have e : rb / 4 * g * Real.sqrt (8 * VNA * ρ / rb) * Real.sqrt (Real.sqrt (π / Bγ))
      = g * (rb / 4 * Real.sqrt (8 * VNA * ρ / rb)) * Real.sqrt (Real.sqrt (π / Bγ)) := by ring
  rw [e, h3]
  ring

end ChiralBound
