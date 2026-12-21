import Mathlib

/-!
# How much can a tiny chiral bias decide which enantiomer wins?

A finite Markov chain stands for any stochastic chemistry (its jump chain): a state `x : S`
holds the molecule counts. The reference kernel `P` is mirror symmetric: a mirror map
`σ : S ≃ S` (swap L and D counts) satisfies `P (σ x) (σ y) = P x y`. The biased kernel is
`P x y * r x y`, where `r` is the likelihood ratio of one step (rate bias after
renormalisation). `w : S → ℝ` is an odd "winner" observable, `w ∘ σ = -w`, `|w| ≤ 1`.
For example `w = 1` if L wins, `-1` if D wins, and `0` for a tie. Then
`expect (P·r) w n x₀ = P(L wins) - P(D wins)` after `n` steps, once the chain has stopped.

Main results:
* `curie`: without bias, a mirror-symmetric start gives `P(L) = P(D)` exactly.
* `selection_bound`: if every step has χ²-divergence at most `η`, then
  `(P(L) - P(D))² ≤ (1 + η)^n - 1`.
* `pv_selection_bound`: every reaction multiplied by `(1 + s ε)`, where `|s| ≤ 1` is the
  chirality sign of the reaction, gives `η = ε²/(1-|ε|)²`. To leading order
  `|P(L) - P(D)| ≤ ε √n`, whatever the mechanism (autocatalysis, inhibition, ...).

The proof needs no path space. `quad` is the recursive form of
`E⁰[(α Λₙ + β + γ w(Xₙ))²] ≥ 0`, with `Λₙ` the likelihood ratio. Its expansion gives a
Cauchy–Schwarz inequality through the quadratic discriminant.
-/

open Finset

namespace ChiralBound

variable {S : Type*} [Fintype S]

/-- `n`-step expectation of `g` under kernel `P`, starting from `x`. -/
def expect (P : S → S → ℝ) (g : S → ℝ) : ℕ → S → ℝ
  | 0, x => g x
  | n + 1, x => ∑ y, P x y * expect P g n y

/-- Second moment of the likelihood ratio, `E⁰ₓ[Λₙ²]`. -/
def lr2 (P r : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, x => ∑ y, P x y * r x y ^ 2 * lr2 P r n y

/-- Recursive form of `E⁰ₓ[(α Λₙ + β + γ g(Xₙ))²]`. -/
def quad (P r : S → S → ℝ) (g : S → ℝ) : ℕ → ℝ → ℝ → ℝ → S → ℝ
  | 0, α, β, γ, x => (α + β + γ * g x) ^ 2
  | n + 1, α, β, γ, x => ∑ y, P x y * quad P r g n (α * r x y) β γ y

section Generic

variable (P r : S → S → ℝ) (g : S → ℝ)

lemma quad_nonneg (hP : ∀ x y, 0 ≤ P x y) :
    ∀ n α β γ x, 0 ≤ quad P r g n α β γ x := by
  intro n
  induction n with
  | zero => intro α β γ x; exact sq_nonneg _
  | succ n ih =>
    intro α β γ x
    simp only [quad]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih _ _ _ _)

lemma quad_expand (h1 : ∀ x, ∑ y, P x y = 1) (hr : ∀ x, ∑ y, P x y * r x y = 1) :
    ∀ n α β γ x, quad P r g n α β γ x =
      α ^ 2 * lr2 P r n x + β ^ 2 + γ ^ 2 * expect P (fun z => g z ^ 2) n x
      + 2 * α * β + 2 * α * γ * expect (fun x y => P x y * r x y) g n x
      + 2 * β * γ * expect P g n x := by
  intro n
  induction n with
  | zero => intro α β γ x; simp only [quad, lr2, expect]; ring
  | succ n ih =>
    intro α β γ x
    simp only [quad, ih]
    have e : ∀ y, P x y * ((α * r x y) ^ 2 * lr2 P r n y + β ^ 2
        + γ ^ 2 * expect P (fun z => g z ^ 2) n y + 2 * (α * r x y) * β
        + 2 * (α * r x y) * γ * expect (fun x y => P x y * r x y) g n y
        + 2 * β * γ * expect P g n y)
        = α ^ 2 * (P x y * r x y ^ 2 * lr2 P r n y) + β ^ 2 * P x y
          + γ ^ 2 * (P x y * expect P (fun z => g z ^ 2) n y)
          + 2 * α * β * (P x y * r x y)
          + 2 * α * γ * (P x y * r x y * expect (fun x y => P x y * r x y) g n y)
          + 2 * β * γ * (P x y * expect P g n y) := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hr, lr2, expect]
    ring

lemma expect_nonneg (hP : ∀ x y, 0 ≤ P x y) (hg : ∀ z, 0 ≤ g z) :
    ∀ n x, 0 ≤ expect P g n x := by
  intro n
  induction n with
  | zero => intro x; exact hg x
  | succ n ih =>
    intro x
    simp only [expect]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih y)

lemma expect_le_one (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hg : ∀ z, g z ≤ 1) : ∀ n x, expect P g n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; exact hg x
  | succ n ih =>
    intro x
    simp only [expect]
    calc ∑ y, P x y * expect P g n y ≤ ∑ y, P x y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP x y)
      _ = 1 := by simp [h1]

/-- The likelihood-ratio second moment grows at most like `(1 + η)^n`. -/
lemma lr2_le (η : ℝ) (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hr : ∀ x, ∑ y, P x y * r x y = 1)
    (hη : ∀ x, ∑ y, P x y * (r x y - 1) ^ 2 ≤ η) (hη0 : 0 ≤ η) :
    ∀ n x, lr2 P r n x ≤ (1 + η) ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [lr2]
  | succ n ih =>
    intro x
    have hsq : ∑ y, P x y * r x y ^ 2 = 1 + ∑ y, P x y * (r x y - 1) ^ 2 := by
      have e : ∀ y, P x y * r x y ^ 2
          = P x y * (r x y - 1) ^ 2 + 2 * (P x y * r x y) - P x y := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, hr, h1]
      ring
    simp only [lr2]
    calc ∑ y, P x y * r x y ^ 2 * lr2 P r n y
        ≤ ∑ y, P x y * r x y ^ 2 * (1 + η) ^ n :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (ih y) (mul_nonneg (hP x y) (sq_nonneg _))
      _ = (1 + η) ^ n * ∑ y, P x y * r x y ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (1 + η) ^ n * (1 + η) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          rw [hsq]; linarith [hη x]
      _ = (1 + η) ^ (n + 1) := by ring

/-- Cauchy–Schwarz on path space, proved through the discriminant:
`(E^ε[g] - E⁰[g])² ≤ (E⁰[Λ²] - 1) · E⁰[g²]`. -/
lemma cs_bound (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hr : ∀ x, ∑ y, P x y * r x y = 1) (n : ℕ) (x : S) :
    (expect (fun x y => P x y * r x y) g n x - expect P g n x) ^ 2
      ≤ (lr2 P r n x - 1) * expect P (fun z => g z ^ 2) n x := by
  have hq : ∀ t : ℝ, 0 ≤ (lr2 P r n x - 1) * (t * t)
      + 2 * (expect (fun x y => P x y * r x y) g n x - expect P g n x) * t
      + expect P (fun z => g z ^ 2) n x := by
    intro t
    have h := quad_nonneg P r g hP n t (-t) 1 x
    rw [quad_expand P r g h1 hr n t (-t) 1 x] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

end Generic

/-- Mirror symmetry of the reference chain makes the expectation of an odd observable odd. -/
lemma expect_odd (P : S → S → ℝ) (σ : S ≃ S) (g : S → ℝ)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hg : ∀ x, g (σ x) = -g x) :
    ∀ n x, expect P g n (σ x) = -expect P g n x := by
  intro n
  induction n with
  | zero => intro x; exact hg x
  | succ n ih =>
    intro x
    simp only [expect]
    calc ∑ y, P (σ x) y * expect P g n y
        = ∑ y, P (σ x) (σ y) * expect P g n (σ y) :=
          (Equiv.sum_comp σ (fun y => P (σ x) y * expect P g n y)).symm
      _ = ∑ y, -(P x y * expect P g n y) :=
          Finset.sum_congr rfl fun y _ => by rw [hPσ, ih]; ring
      _ = -∑ y, P x y * expect P g n y := by rw [Finset.sum_neg_distrib]

/-- **Curie principle.** Mirror-symmetric dynamics from a mirror-symmetric start:
`P(L wins) - P(D wins) = 0` exactly, at every time. -/
theorem curie (P : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (x₀ : S) (hx₀ : σ x₀ = x₀) (n : ℕ) : expect P w n x₀ = 0 := by
  have h := expect_odd P σ w hPσ hw n x₀
  rw [hx₀] at h
  linarith

/-- **Selection bound.** A mirror-symmetric reference chain plus a bias with per-step
χ²-divergence at most `η`: `(P(L) - P(D))² ≤ (1 + η)^n - 1` after `n` steps. No
amplification mechanism can beat it. -/
theorem selection_bound (P r : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ) (η : ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hr : ∀ x, ∑ y, P x y * r x y = 1)
    (hη : ∀ x, ∑ y, P x y * (r x y - 1) ^ 2 ≤ η)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, w x ^ 2 ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    (expect (fun x y => P x y * r x y) w n x₀) ^ 2 ≤ (1 + η) ^ n - 1 := by
  have hη0 : 0 ≤ η :=
    le_trans (Finset.sum_nonneg fun y _ => mul_nonneg (hP x₀ y) (sq_nonneg _)) (hη x₀)
  have hcs := cs_bound P r w hP h1 hr n x₀
  rw [curie P σ w hPσ hw x₀ hx₀ n, sub_zero] at hcs
  have hc0 : 0 ≤ expect P (fun z => w z ^ 2) n x₀ :=
    expect_nonneg P _ hP (fun z => sq_nonneg _) n x₀
  have hc1 : expect P (fun z => w z ^ 2) n x₀ ≤ 1 := expect_le_one P _ hP h1 hw1 n x₀
  have hW : lr2 P r n x₀ ≤ (1 + η) ^ n := lr2_le P r η hP h1 hr hη hη0 n x₀
  have hpow : 1 ≤ (1 + η) ^ n := one_le_pow₀ (by linarith)
  rcases le_total 0 (lr2 P r n x₀ - 1) with hW1 | hW1
  · nlinarith [mul_le_mul_of_nonneg_left hc1 hW1]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hW1 hc0]

section ParityViolation

variable (P s : S → S → ℝ)

lemma abs_wavg_le (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (x : S) : |∑ y, P x y * s x y| ≤ 1 := by
  calc |∑ y, P x y * s x y| ≤ ∑ y, |P x y * s x y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, P x y * |s x y| :=
        Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hP x y)]
    _ ≤ ∑ y, P x y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hs x y) (hP x y)
    _ = 1 := by simp [h1]

/-- Renormalised one-step likelihood ratio of a rate bias `1 + s ε`. -/
noncomputable def pvRatio (ε : ℝ) (x y : S) : ℝ :=
  (1 + s x y * ε) / (1 + (∑ z, P x z * s x z) * ε)

lemma pvRatio_sum (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (ε : ℝ) (hε : |ε| < 1) (x : S) :
    ∑ y, P x y * pvRatio P s ε x y = 1 := by
  have hm1 := abs_wavg_le P s hP h1 hs x
  have hD : 0 < 1 + (∑ z, P x z * s x z) * ε := by
    have h' : |(∑ z, P x z * s x z) * ε| ≤ |ε| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hm1
    linarith [neg_abs_le ((∑ z, P x z * s x z) * ε)]
  have e : ∀ y, P x y * pvRatio P s ε x y
      = (P x y + ε * (P x y * s x y)) / (1 + (∑ z, P x z * s x z) * ε) := by
    intro y; unfold pvRatio; ring
  rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1, div_eq_one_iff_eq hD.ne']
  ring

lemma pvRatio_chi2 (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (ε : ℝ) (hε : |ε| < 1) (x : S) :
    ∑ y, P x y * (pvRatio P s ε x y - 1) ^ 2 ≤ ε ^ 2 / (1 - |ε|) ^ 2 := by
  unfold pvRatio
  set m := ∑ z, P x z * s x z with hm
  have hm1 : |m| ≤ 1 := abs_wavg_le P s hP h1 hs x
  have hD : 1 - |ε| ≤ 1 + m * ε := by
    have h' : |m * ε| ≤ |ε| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hm1
    linarith [neg_abs_le (m * ε)]
  have hpos : 0 < 1 - |ε| := by linarith
  have hDne : 1 + m * ε ≠ 0 := by linarith
  have key : ∀ y, P x y * ((1 + s x y * ε) / (1 + m * ε) - 1) ^ 2
      = ε ^ 2 / (1 + m * ε) ^ 2 * (P x y * (s x y - m) ^ 2) := by
    intro y
    rw [div_sub_one hDne, div_pow]
    have e : 1 + s x y * ε - (1 + m * ε) = ε * (s x y - m) := by ring
    rw [e]; ring
  rw [Finset.sum_congr rfl (fun y _ => key y), ← Finset.mul_sum]
  have hs2 : ∑ y, P x y * s x y ^ 2 ≤ 1 :=
    calc ∑ y, P x y * s x y ^ 2 ≤ ∑ y, P x y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mpr (hs x y)) (hP x y)
      _ = 1 := by simp [h1]
  have hvar : ∑ y, P x y * (s x y - m) ^ 2 ≤ 1 := by
    have e : ∀ y, P x y * (s x y - m) ^ 2
        = P x y * s x y ^ 2 - 2 * m * (P x y * s x y) + m ^ 2 * P x y := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, ← hm]
    nlinarith [sq_nonneg m]
  calc ε ^ 2 / (1 + m * ε) ^ 2 * ∑ y, P x y * (s x y - m) ^ 2
      ≤ ε ^ 2 / (1 + m * ε) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ ≤ ε ^ 2 / (1 - |ε|) ^ 2 := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ hpos.le hD 2)

/-- **Parity-violating bias.** Every reaction's rate is multiplied by `1 + s ε`, with
chirality sign `|s| ≤ 1` (+1 makes L, -1 makes D, 0 achiral). For a mirror-symmetric
reference chain from a racemic start, after `n` reaction events:
`(P(L) - P(D))² ≤ (1 + ε²/(1-|ε|)²)^n - 1`, i.e. `|P(L) - P(D)| ≲ ε √n`. -/
theorem pv_selection_bound (σ : S ≃ S) (w : S → ℝ) (ε : ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (hε : |ε| < 1)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, w x ^ 2 ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    (expect (fun x y => P x y * pvRatio P s ε x y) w n x₀) ^ 2
      ≤ (1 + ε ^ 2 / (1 - |ε|) ^ 2) ^ n - 1 :=
  selection_bound P (pvRatio P s ε) σ w _ x₀ hP h1
    (pvRatio_sum P s hP h1 hs ε hε) (pvRatio_chi2 P s hP h1 hs ε hε)
    hPσ hw hw1 hx₀ n

end ParityViolation

end ChiralBound
