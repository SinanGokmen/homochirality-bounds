import ChiralBound.TV

/-!
# The slope bound: sensitivity at most √(expected number of chiral events)

For the parity-violating bias of `Basic.lean` (every reaction multiplied by `1 + s ε`) we prove:

* `pv_hasDerivAt`: the map `ε ↦ P_ε(L) - P_ε(D)` is differentiable at `ε = 0`, with
  derivative `sens`, the recursive form of `E⁰[w(Xₙ) · Zₙ]`. Here `Zₙ = Σₖ ξ(Xₖ, Xₖ₊₁)` is the
  score and `ξ = s - m` (m = mean chirality sign of the step).
* `sens_sq_le`: `sens² ≤ fisher · E⁰[w²]` (Cauchy–Schwarz on the score; `fisher = E⁰[Zₙ²]`).
* `fisher_le_count`: `fisher ≤ E⁰[Σₖ s²]`, the expected number of chiral events when
  `s ∈ {-1, 0, 1}`.
* `pv_slope_bound`: `(d/dε (P(L) - P(D)) at 0)² ≤ E⁰[number of chiral events]`.

Unlike `pv_selection_bound`, the number of chiral events may be random (only its mean enters),
so the bound covers stopped and open systems. It is attained by a threshold (SPRT) mechanism.
-/

open Finset

namespace ChiralBound

variable {S : Type*} [Fintype S]

/-- Recursive form of `E⁰ₓ[Zₙ · w(Xₙ)]` for the score increments `ξ`. -/
def sens (P ξ : S → S → ℝ) (w : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => ∑ y, P x y * (ξ x y * expect P w n y + sens P ξ w n y)

/-- Recursive form of `E⁰ₓ[Σₖ ξ(Xₖ, Xₖ₊₁)²]` (path Fisher information). -/
def fisher (P ξ : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => ∑ y, P x y * (ξ x y ^ 2 + fisher P ξ n y)

/-- Recursive form of `E⁰ₓ[Σₖ s(Xₖ, Xₖ₊₁)²]`: the expected number of chiral events. -/
def chiralCount (P s : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => ∑ y, P x y * (s x y ^ 2 + chiralCount P s n y)

/-- Recursive form of `E⁰ₓ[f(z + Zₙ, Xₙ)]`. -/
def zexp (P ξ : S → S → ℝ) (f : ℝ → S → ℝ) : ℕ → ℝ → S → ℝ
  | 0, z, x => f z x
  | n + 1, z, x => ∑ y, P x y * zexp P ξ f n (z + ξ x y) y

section Score

variable (P ξ : S → S → ℝ) (w : S → ℝ)

lemma zexp_nonneg (hP : ∀ x y, 0 ≤ P x y) (f : ℝ → S → ℝ) (hf : ∀ z x, 0 ≤ f z x) :
    ∀ n z x, 0 ≤ zexp P ξ f n z x := by
  intro n
  induction n with
  | zero => intro z x; exact hf z x
  | succ n ih =>
    intro z x
    simp only [zexp]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih _ _)

/-- Expansion of `E⁰[a (z+Z)² + b (z+Z) w + c w²]`; uses `E[ξ | x] = 0` (score is a martingale). -/
lemma zexp_combo (h1 : ∀ x, ∑ y, P x y = 1) (hξ : ∀ x, ∑ y, P x y * ξ x y = 0) (a b c : ℝ) :
    ∀ n z x, zexp P ξ (fun z x => a * z ^ 2 + b * z * w x + c * w x ^ 2) n z x
      = a * (z ^ 2 + fisher P ξ n x) + b * (z * expect P w n x + sens P ξ w n x)
        + c * expect P (fun y => w y ^ 2) n x := by
  intro n
  induction n with
  | zero => intro z x; simp only [zexp, fisher, sens, expect]; ring
  | succ n ih =>
    intro z x
    simp only [zexp, ih]
    have e : ∀ y, P x y * (a * ((z + ξ x y) ^ 2 + fisher P ξ n y)
        + b * ((z + ξ x y) * expect P w n y + sens P ξ w n y)
        + c * expect P (fun y => w y ^ 2) n y)
        = a * z ^ 2 * P x y + 2 * a * z * (P x y * ξ x y)
          + a * (P x y * (ξ x y ^ 2 + fisher P ξ n y))
          + b * z * (P x y * expect P w n y)
          + b * (P x y * (ξ x y * expect P w n y + sens P ξ w n y))
          + c * (P x y * expect P (fun y => w y ^ 2) n y) := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hξ, fisher, sens, expect]
    ring

/-- Cauchy–Schwarz on the score: `E⁰[wZ]² ≤ E⁰[Z²] E⁰[w²]`. -/
theorem sens_sq_le (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hξ : ∀ x, ∑ y, P x y * ξ x y = 0) (n : ℕ) (x : S) :
    sens P ξ w n x ^ 2 ≤ fisher P ξ n x * expect P (fun y => w y ^ 2) n x := by
  have hq : ∀ t : ℝ, 0 ≤ fisher P ξ n x * (t * t) + 2 * sens P ξ w n x * t
      + expect P (fun y => w y ^ 2) n x := by
    intro t
    have h := zexp_nonneg P ξ hP (fun z x => (t * z + w x) ^ 2) (fun _ _ => sq_nonneg _) n 0 x
    have e : (fun z (y : S) => (t * z + w y) ^ 2)
        = fun z y => t ^ 2 * z ^ 2 + (2 * t) * z * w y + 1 * w y ^ 2 := by
      funext z y; ring
    rw [e, zexp_combo P ξ w h1 hξ] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

lemma fisher_nonneg (hP : ∀ x y, 0 ≤ P x y) : ∀ n x, 0 ≤ fisher P ξ n x := by
  intro n
  induction n with
  | zero => intro x; simp [fisher]
  | succ n ih =>
    intro x
    simp only [fisher]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (add_nonneg (sq_nonneg _) (ih y))

end Score

section PVSlope

variable (P s : S → S → ℝ) (w : S → ℝ)

/-- Mean chirality sign of a step from `x`. -/
def msign (x : S) : ℝ := ∑ z, P x z * s x z

/-- Score increment of the parity-violating bias: `ξ = s - m`. -/
def pvScore (x y : S) : ℝ := s x y - msign P s x

lemma pvScore_mean (h1 : ∀ x, ∑ y, P x y = 1) (x : S) :
    ∑ y, P x y * pvScore P s x y = 0 := by
  unfold pvScore msign
  have e : ∀ y, P x y * (s x y - ∑ z, P x z * s x z)
      = P x y * s x y - (∑ z, P x z * s x z) * P x y := fun y => by ring
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- Variance ≤ second moment, summed along the path: Fisher ≤ expected chiral events. -/
lemma fisher_le_count (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) :
    ∀ n x, fisher P (pvScore P s) n x ≤ chiralCount P s n x := by
  intro n
  induction n with
  | zero => intro x; simp [fisher, chiralCount]
  | succ n ih =>
    intro x
    simp only [fisher, chiralCount]
    have hvar : ∑ y, P x y * pvScore P s x y ^ 2 ≤ ∑ y, P x y * s x y ^ 2 := by
      unfold pvScore msign
      set m := ∑ z, P x z * s x z with hm
      have e : ∀ y, P x y * (s x y - m) ^ 2
          = P x y * s x y ^ 2 - 2 * m * (P x y * s x y) + m ^ 2 * P x y := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, h1, ← hm]
      nlinarith [sq_nonneg m]
    have hrest : ∑ y, P x y * fisher P (pvScore P s) n y ≤ ∑ y, P x y * chiralCount P s n y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP x y)
    have e1 : ∑ y, P x y * (pvScore P s x y ^ 2 + fisher P (pvScore P s) n y)
        = ∑ y, P x y * pvScore P s x y ^ 2 + ∑ y, P x y * fisher P (pvScore P s) n y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ y, P x y * (s x y ^ 2 + chiralCount P s n y)
        = ∑ y, P x y * s x y ^ 2 + ∑ y, P x y * chiralCount P s n y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, e2]
    linarith

lemma pvRatio_zero (x y : S) : pvRatio P s 0 x y = 1 := by simp [pvRatio]

lemma pvRatio_hasDerivAt (x y : S) :
    HasDerivAt (fun ε => pvRatio P s ε x y) (pvScore P s x y) 0 := by
  unfold pvRatio pvScore msign
  have hn : HasDerivAt (fun ε : ℝ => 1 + s x y * ε) (s x y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (s x y)).const_add 1
  have hd : HasDerivAt (fun ε : ℝ => 1 + (∑ z, P x z * s x z) * ε) (∑ z, P x z * s x z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (∑ z, P x z * s x z)).const_add 1
  have h := hn.div hd (by simp)
  convert h using 1
  simp

/-- **The slope is the score correlation.** `d/dε E^ε[w(Xₙ)]` at `ε = 0` equals
`E⁰[w(Xₙ) Zₙ]` (`sens`). -/
theorem pv_hasDerivAt : ∀ n x,
    HasDerivAt (fun ε => expect (fun x y => P x y * pvRatio P s ε x y) w n x)
      (sens P (pvScore P s) w n x) 0 := by
  have h0 : (fun x y => P x y * pvRatio P s 0 x y) = P := by
    funext a b; rw [pvRatio_zero, mul_one]
  intro n
  induction n with
  | zero => intro x; simp only [expect, sens]; exact hasDerivAt_const _ _
  | succ n ih =>
    intro x
    simp only [expect, sens]
    have hterm : ∀ y ∈ (Finset.univ : Finset S),
        HasDerivAt (fun ε => P x y * pvRatio P s ε x y
            * expect (fun x y => P x y * pvRatio P s ε x y) w n y)
          (P x y * (pvScore P s x y * expect P w n y + sens P (pvScore P s) w n y)) 0 := by
      intro y _
      have h := ((pvRatio_hasDerivAt P s x y).const_mul (P x y)).mul (ih y)
      have e0 : expect (fun x y => P x y * pvRatio P s 0 x y) w n y = expect P w n y := by
        rw [h0]
      convert h using 1
      rw [e0, pvRatio_zero]
      ring
    exact HasDerivAt.fun_sum hterm

/-- **Slope bound.** For a mirror-symmetric chemistry with racemic start, the sensitivity of
`P(L wins) - P(D wins)` to the parity-violating bias at `ε = 0` satisfies
`slope² ≤ E⁰[number of chiral events]` (`s ∈ {-1,0,1}` makes `s²` the chiral-event indicator).
The value at `ε = 0` is `0` (`curie`), so `|P(L) - P(D)| ≈ |slope| ε ≤ ε √(E⁰[#chiral])`. -/
theorem pv_slope_bound (σ : S ≃ S) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, w x ^ 2 ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    expect P w n x₀ = 0 ∧
    HasDerivAt (fun ε => expect (fun x y => P x y * pvRatio P s ε x y) w n x₀)
      (sens P (pvScore P s) w n x₀) 0 ∧
    sens P (pvScore P s) w n x₀ ^ 2 ≤ chiralCount P s n x₀ := by
  refine ⟨curie P σ w hPσ hw x₀ hx₀ n, pv_hasDerivAt P s w n x₀, ?_⟩
  have hcs := sens_sq_le P (pvScore P s) w hP h1 (pvScore_mean P s h1) n x₀
  have hF0 := fisher_nonneg P (pvScore P s) hP n x₀
  have hF := fisher_le_count P s hP h1 n x₀
  have hC1 : expect P (fun y => w y ^ 2) n x₀ ≤ 1 := expect_le_one P _ hP h1 hw1 n x₀
  have hC0 : 0 ≤ expect P (fun y => w y ^ 2) n x₀ :=
    expect_nonneg P _ hP (fun z => sq_nonneg _) n x₀
  calc sens P (pvScore P s) w n x₀ ^ 2
      ≤ fisher P (pvScore P s) n x₀ * expect P (fun y => w y ^ 2) n x₀ := hcs
    _ ≤ fisher P (pvScore P s) n x₀ * 1 := mul_le_mul_of_nonneg_left hC1 hF0
    _ ≤ chiralCount P s n x₀ := by linarith

end PVSlope

end ChiralBound
