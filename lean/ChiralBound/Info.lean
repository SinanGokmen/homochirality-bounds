import ChiralBound.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Information form of the selection bound

Let the favoured hand `H` be L or D with probability ½ each (we do not know the sign of the
parity-violating energy), and let the chemistry output a decision `D ∈ {L, D}`. By mirror
symmetry `P(D = H) = (1 + δ)/2` with `δ = P(L wins) - P(D wins)`, so `H → D` is a binary
symmetric channel. Its mutual information in nats is
`miSym δ = ((1+δ)/2) log(1+δ) + ((1-δ)/2) log(1-δ) = log 2 - h((1+δ)/2)`.

* `miSym_eq_sum`, `miSym_eq_binEntropy`: the definition is the textbook
  `Σ p(h,d) log(p(h,d)/(p(h)p(d)))`, and `log 2 - binEntropy` with Mathlib's binary entropy.
* `miSym_le_sq`: `I ≤ δ²`, by `log x ≤ x - 1`.
* `info_bound`: with per-step χ²-divergence `η`, `I(H; D) ≤ (1 + η)ⁿ - 1 ≈ n η`.
* `pv_info_bound`: for the parity-violating bias, `I(H; D) ≤ (1 + ε²/(1-|ε|)²)ⁿ - 1`.

Reading: each chiral event can carry at most about `ε²` nats about the sign of the bias, and no
autocatalytic feedback raises this (the chain may depend on its whole state, as in a channel with
feedback). The decision holds at most `n` times that.
-/

open Real Finset

namespace ChiralBound

/-- Mutual information (nats) of the mirror-symmetric binary channel with `P(D = H) = (1+δ)/2`,
uniform input. -/
noncomputable def miSym (δ : ℝ) : ℝ :=
  (1 + δ) / 2 * Real.log (1 + δ) + (1 - δ) / 2 * Real.log (1 - δ)

/-- `miSym` is `Σ_{h,d} p(h,d) log (p(h,d) / (p(h) p(d)))` for `p(h,d) = (1 ± δ)/4`,
`p(h) = p(d) = 1/2`. -/
lemma miSym_eq_sum (δ : ℝ) :
    miSym δ = 2 * ((1 + δ) / 4 * Real.log (((1 + δ) / 4) / (1 / 2 * (1 / 2))))
      + 2 * ((1 - δ) / 4 * Real.log (((1 - δ) / 4) / (1 / 2 * (1 / 2)))) := by
  have e1 : ((1 + δ) / 4) / (1 / 2 * (1 / 2)) = 1 + δ := by ring
  have e2 : ((1 - δ) / 4) / (1 / 2 * (1 / 2)) = 1 - δ := by ring
  rw [e1, e2, miSym]; ring

/-- `miSym δ = log 2 - h((1+δ)/2)` with Mathlib's `Real.binEntropy`. -/
lemma miSym_eq_binEntropy (δ : ℝ) (hδ : |δ| < 1) :
    miSym δ = Real.log 2 - Real.binEntropy ((1 + δ) / 2) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hδ
  have hp : (1 + δ) / 2 ≠ 0 := by intro h; linarith
  have hq : 1 - (1 + δ) / 2 ≠ 0 := by intro h; linarith
  have h1 : 1 + δ ≠ 0 := by intro h; linarith
  have h2 : 1 - δ ≠ 0 := by intro h; linarith
  have e : 1 - (1 + δ) / 2 = (1 - δ) / 2 := by ring
  unfold miSym Real.binEntropy
  rw [Real.log_inv, Real.log_inv, e, Real.log_div h1 two_ne_zero, Real.log_div h2 two_ne_zero]
  ring

/-- **`I ≤ δ²`.** -/
theorem miSym_le_sq (δ : ℝ) (hδ : |δ| ≤ 1) : miSym δ ≤ δ ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hδ
  have ha : (1 + δ) * Real.log (1 + δ) ≤ (1 + δ) * δ := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 + δ by linarith) with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h]) h.le
  have hb : (1 - δ) * Real.log (1 - δ) ≤ (1 - δ) * (-δ) := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - δ by linarith) with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h]) h.le
  unfold miSym
  nlinarith

variable {S : Type*} [Fintype S]

lemma expect_neg (P : S → S → ℝ) (g : S → ℝ) :
    ∀ n x, expect P (fun y => -g y) n x = -expect P g n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [expect, ih, mul_neg, Finset.sum_neg_distrib]

lemma abs_expect_le_one (Q : S → S → ℝ) (g : S → ℝ) (hQ : ∀ x y, 0 ≤ Q x y)
    (h1 : ∀ x, ∑ y, Q x y = 1) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) (x : S) :
    |expect Q g n x| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h := expect_le_one Q (fun y => -g y) hQ h1 (fun y => by linarith [neg_le_abs (g y), hg y]) n x
    rw [expect_neg] at h
    linarith
  · exact expect_le_one Q g hQ h1 (fun y => le_trans (le_abs_self _) (hg y)) n x

/-- **Information bound.** A mirror-symmetric chemistry with per-step χ²-divergence `η`
(any feedback allowed): the decision carries at most `(1+η)ⁿ - 1` nats about the favoured hand. -/
theorem info_bound (P r : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ) (η : ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1) (hr0 : ∀ x y, 0 ≤ r x y)
    (hr : ∀ x, ∑ y, P x y * r x y = 1)
    (hη : ∀ x, ∑ y, P x y * (r x y - 1) ^ 2 ≤ η)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    miSym (expect (fun x y => P x y * r x y) w n x₀) ≤ (1 + η) ^ n - 1 := by
  have hw2 : ∀ x, w x ^ 2 ≤ 1 := fun x => (sq_le_one_iff_abs_le_one _).mpr (hw1 x)
  have hsel := selection_bound P r σ w η x₀ hP h1 hr hη hPσ hw hw2 hx₀ n
  have hδ := abs_expect_le_one (fun x y => P x y * r x y) w
    (fun x y => mul_nonneg (hP x y) (hr0 x y)) hr hw1 n x₀
  exact le_trans (miSym_le_sq _ hδ) hsel

lemma pvRatio_nonneg (P s : S → S → ℝ) (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (ε : ℝ) (hε : |ε| < 1) (x y : S) : 0 ≤ pvRatio P s ε x y := by
  unfold pvRatio
  have hm := abs_wavg_le P s hP h1 hs x
  have hnum : |s x y * ε| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs x y)
  have hden : |(∑ z, P x z * s x z) * ε| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hm
  apply div_nonneg
  · linarith [neg_abs_le (s x y * ε)]
  · linarith [neg_abs_le ((∑ z, P x z * s x z) * ε)]

/-- **Information bound for parity violation.** -/
theorem pv_info_bound (P s : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ) (ε : ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hs : ∀ x y, |s x y| ≤ 1) (hε : |ε| < 1)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    miSym (expect (fun x y => P x y * pvRatio P s ε x y) w n x₀)
      ≤ (1 + ε ^ 2 / (1 - |ε|) ^ 2) ^ n - 1 :=
  info_bound P (pvRatio P s ε) σ w _ x₀ hP h1 (pvRatio_nonneg P s hP h1 hs ε hε)
    (pvRatio_sum P s hP h1 hs ε hε) (pvRatio_chi2 P s hP h1 hs ε hε) hPσ hw hw1 hx₀ n

end ChiralBound
