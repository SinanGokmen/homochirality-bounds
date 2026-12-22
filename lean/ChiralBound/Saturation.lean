import ChiralBound.Conjecture1

/-!
# The threshold memory in closed form

Counter `i = −L … L`; neighbours joined through `A` (`c = +1`) and `B` (`c = −1`). Along
`i → A → i+1 → B → i` the forward and backward rates are `f = e^{α/2}`, `g = e^{−α/2}`. The two ends absorb.
With `h` linear in `i` (step `D`), `h(A) = h_i + D f/(f+g)`, `h(B) = h_i + D g/(f+g)`:

* `sat_harmonic_A/B/i`: `h` solves the backward stationary equation at every state;
* `sat_score`: first-order gain per unit time at a counter state is `D (f − g)`, and the exits from `A`
  contribute nothing (`sat_exit`);
* `sat_ratio`: with mean time `L²/(2ρ)`, `ρ = (f² + g²)/(f + g)`, the slope is `S = (L/2) tanh α` and the
  medium entropy `Σ = 2 α L² tanh α`, so `S² = (tanh α/α) · m² Σ/2` with `m = 1/2`;
* `sat_limit`: `tanh α/α → 1`: the coefficient of `m √(Σ/2)` cannot be lowered.

The mean exit time, the use of the ends as absorbing and the `O(1)` latch entropy are on paper.
-/

open Filter Topology

namespace ChiralBound

section Saturation

variable (f g D : ℝ)

lemma sat_harmonic_A (hs : f + g ≠ 0) :
    f * (D - D * f / (f + g)) + g * (0 - D * f / (f + g)) = 0 := by field_simp; ring

lemma sat_harmonic_B (hs : f + g ≠ 0) :
    f * (0 - D * g / (f + g)) + g * (D - D * g / (f + g)) = 0 := by field_simp; ring

/-- At a counter state: to `A_i` (rate `f`), `B_i` (`g`), `A_{i−1}` (`g`), `B_{i−1}` (`f`). -/
lemma sat_harmonic_i (hs : f + g ≠ 0) :
    f * (D * f / (f + g)) + g * (D * g / (f + g)) + g * (D * f / (f + g) - D)
      + f * (D * g / (f + g) - D) = 0 := by field_simp; ring

/-- Score weights `(c_y − c_x)/2`: `+1/2` into `A`, `−1/2` into `B`. -/
lemma sat_score (hs : f + g ≠ 0) :
    f * (1 / 2) * (D * f / (f + g)) + g * (-1 / 2) * (D * g / (f + g))
      + g * (1 / 2) * (D * f / (f + g) - D) + f * (-1 / 2) * (D * g / (f + g) - D)
      = D * (f - g) := by field_simp; ring

lemma sat_exit (hs : f + g ≠ 0) :
    f * (-1 / 2) * (D - D * f / (f + g)) + g * (-1 / 2) * (0 - D * f / (f + g)) = 0 := by
  field_simp; ring

/-- `(f² − g²)/(f² + g²) = tanh α` for `f = e^{α/2}`, `g = e^{−α/2}`. -/
lemma sat_tanh (α : ℝ) :
    (Real.exp (α / 2) ^ 2 - Real.exp (-(α / 2)) ^ 2)
      / (Real.exp (α / 2) ^ 2 + Real.exp (-(α / 2)) ^ 2) = Real.tanh α := by
  have e1 : Real.exp (α / 2) ^ 2 = Real.exp α := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(α / 2)) ^ 2 = Real.exp (-α) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have : 0 < Real.exp α + Real.exp (-α) := by positivity
  field_simp

/-- **Closed form.** Slope = gain rate × mean time, entropy = `4 α (f − g)` × mean time. -/
theorem sat_ratio (L α : ℝ) (hL : 0 < L) (hα : 0 < α) :
    let f := Real.exp (α / 2)
    let g := Real.exp (-(α / 2))
    let T := L ^ 2 / (2 * ((f ^ 2 + g ^ 2) / (f + g)))
    let S := 1 / L * (f - g) * T
    let Sg := 4 * α * (f - g) * T
    S = L / 2 * Real.tanh α ∧ Sg = 2 * α * L ^ 2 * Real.tanh α ∧
      S ^ 2 = Real.tanh α / α * ((1 / 2) ^ 2 * (Sg / 2)) := by
  intro f g T S Sg
  have hf : 0 < f := Real.exp_pos _
  have hg : 0 < g := Real.exp_pos _
  have ht : (f ^ 2 - g ^ 2) / (f ^ 2 + g ^ 2) = Real.tanh α := sat_tanh α
  have hs : 0 < f ^ 2 + g ^ 2 := by positivity
  have h1 : S = L / 2 * Real.tanh α := by
    rw [← ht]; simp only [S, T]; field_simp; ring
  have h2 : Sg = 2 * α * L ^ 2 * Real.tanh α := by
    rw [← ht]; simp only [Sg, T]; field_simp; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; field_simp
  try ring

/-- `tanh α/α → 1` as `α → 0`. -/
theorem sat_limit : Tendsto (fun α : ℝ => Real.tanh α / α) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt Real.tanh 1 0 := by
    have := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
    have e : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
    rw [e]; simpa using this
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h1
  refine h2.congr fun a => ?_
  simp [div_eq_inv_mul]

end Saturation

end ChiralBound

