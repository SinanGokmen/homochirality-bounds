import ChiralBound.Basic

/-!
# The sharp finite-bias bound: total variation

`pexp P r f n λ x` is the recursive form of `E⁰ₓ[f(λ Λₙ, Xₙ)]`, where `Λₙ` is the
likelihood ratio of the first `n` steps. As with `quad`, no path space is built.

* `tv_bound`: `|P(L) - P(D)| ≤ E⁰|Λₙ - 1|` (twice the total-variation distance between
  the biased and the unbiased path laws). The winner observable attaining it is
  `w = sign(Λₙ - 1)` (Neyman–Pearson), so this is the best possible bound in terms of the
  path laws alone.
* `tv_le_chi2`: `(E⁰|Λₙ - 1|)² ≤ E⁰[Λₙ²] - 1`, so the chain
  `|P(L) - P(D)| ≤ E⁰|Λₙ - 1| ≤ √(E⁰Λₙ² - 1) ≤ √((1+η)ⁿ - 1)` holds (`selection_chain`).
-/

open Finset

namespace ChiralBound

variable {S : Type*} [Fintype S]

/-- Recursive form of `E⁰ₓ[f(λ Λₙ, Xₙ)]`. -/
def pexp (P r : S → S → ℝ) (f : ℝ → S → ℝ) : ℕ → ℝ → S → ℝ
  | 0, l, x => f l x
  | n + 1, l, x => ∑ y, P x y * pexp P r f n (l * r x y) y

section PathExpectation

variable (P r : S → S → ℝ)

lemma pexp_mono (hP : ∀ x y, 0 ≤ P x y) (f g : ℝ → S → ℝ) (hfg : ∀ l x, f l x ≤ g l x) :
    ∀ n l x, pexp P r f n l x ≤ pexp P r g n l x := by
  intro n
  induction n with
  | zero => intro l x; exact hfg l x
  | succ n ih =>
    intro l x
    simp only [pexp]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _) (hP x y)

lemma pexp_nonneg (hP : ∀ x y, 0 ≤ P x y) (f : ℝ → S → ℝ) (hf : ∀ l x, 0 ≤ f l x) :
    ∀ n l x, 0 ≤ pexp P r f n l x := by
  intro n
  induction n with
  | zero => intro l x; exact hf l x
  | succ n ih =>
    intro l x
    simp only [pexp]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih _ _)

/-- `E⁰[λΛₙ g(Xₙ)] = λ E^ε[g(Xₙ)]` (change of measure). -/
lemma pexp_lin (g : S → ℝ) :
    ∀ n l x, pexp P r (fun l x => l * g x) n l x
      = l * expect (fun x y => P x y * r x y) g n x := by
  intro n
  induction n with
  | zero => intro l x; rfl
  | succ n ih =>
    intro l x
    simp only [pexp, ih, expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- An observable not involving `Λ` has its reference expectation. -/
lemma pexp_const (g : S → ℝ) :
    ∀ n l x, pexp P r (fun _ x => g x) n l x = expect P g n x := by
  intro n
  induction n with
  | zero => intro l x; rfl
  | succ n ih =>
    intro l x
    simp only [pexp, ih, expect]

lemma pexp_neg (f : ℝ → S → ℝ) :
    ∀ n l x, pexp P r (fun l x => -f l x) n l x = -pexp P r f n l x := by
  intro n
  induction n with
  | zero => intro l x; rfl
  | succ n ih =>
    intro l x
    simp only [pexp, ih, mul_neg, Finset.sum_neg_distrib]

lemma pexp_sub (f g : ℝ → S → ℝ) :
    ∀ n l x, pexp P r (fun l x => f l x - g l x) n l x
      = pexp P r f n l x - pexp P r g n l x := by
  intro n
  induction n with
  | zero => intro l x; rfl
  | succ n ih =>
    intro l x
    simp only [pexp, ih, mul_sub, Finset.sum_sub_distrib]

/-- Expansion used for the χ² comparison: a quadratic polynomial in `Λ` plus a free term. -/
lemma pexp_combo (h1 : ∀ x, ∑ y, P x y = 1) (hr : ∀ x, ∑ y, P x y * r x y = 1)
    (h : ℝ → ℝ) (a b c d : ℝ) :
    ∀ n l x, pexp P r (fun l _ => a * l ^ 2 + b * l + c * h l + d) n l x
      = a * l ^ 2 * lr2 P r n x + b * l + c * pexp P r (fun l _ => h l) n l x + d := by
  intro n
  induction n with
  | zero => intro l x; simp [pexp, lr2]
  | succ n ih =>
    intro l x
    simp only [pexp, ih]
    have e : ∀ y, P x y * (a * (l * r x y) ^ 2 * lr2 P r n y + b * (l * r x y)
        + c * pexp P r (fun l _ => h l) n (l * r x y) y + d)
        = a * l ^ 2 * (P x y * r x y ^ 2 * lr2 P r n y) + b * l * (P x y * r x y)
          + c * (P x y * pexp P r (fun l _ => h l) n (l * r x y) y) + d * P x y := by
      intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hr, lr2]
    ring

/-- `(E⁰|Λₙ - 1|)² ≤ E⁰[Λₙ²] - 1`: total variation is at most the χ² bound. -/
theorem tv_le_chi2 (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hr : ∀ x, ∑ y, P x y * r x y = 1) (n : ℕ) (x : S) :
    (pexp P r (fun l _ => |l - 1|) n 1 x) ^ 2 ≤ lr2 P r n x - 1 := by
  set A := pexp P r (fun l _ => |l - 1|) n 1 x with hA
  have hnn := pexp_nonneg P r hP (fun l _ => (|l - 1| - A) ^ 2) (fun _ _ => sq_nonneg _) n 1 x
  have e : (fun l (_ : S) => (|l - 1| - A) ^ 2)
      = fun l _ => 1 * l ^ 2 + (-2) * l + (-2 * A) * |l - 1| + (1 + A ^ 2) := by
    funext l y
    rw [sub_sq, sq_abs]
    ring
  rw [e, pexp_combo P r h1 hr (fun l => |l - 1|)] at hnn
  rw [← hA] at hnn
  nlinarith [hnn]

end PathExpectation

/-- **Total-variation selection bound.** Mirror-symmetric reference chain, racemic start,
odd winner `|w| ≤ 1`: `|P(L) - P(D)| ≤ E⁰|Λₙ - 1|`. Equality for `w = sign(Λₙ - 1)`. -/
theorem tv_bound (P r : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    |expect (fun x y => P x y * r x y) w n x₀| ≤ pexp P r (fun l _ => |l - 1|) n 1 x₀ := by
  -- E^ε[w] = E⁰[(Λ - 1) w], because E⁰[w] = 0 (Curie)
  have hdiff : pexp P r (fun l x => l * w x - w x) n 1 x₀
      = expect (fun x y => P x y * r x y) w n x₀ := by
    rw [pexp_sub P r (fun l x => l * w x) (fun _ x => w x), pexp_lin, pexp_const,
      curie P σ w hPσ hw x₀ hx₀ n]
    ring
  have hup : ∀ l x, l * w x - w x ≤ |l - 1| := by
    intro l x
    have h : |(l - 1) * w x| ≤ |l - 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw1 x)
    have e : l * w x - w x = (l - 1) * w x := by ring
    rw [e]; exact le_trans (le_abs_self _) h
  have hlo : ∀ l x, -(l * w x - w x) ≤ |l - 1| := by
    intro l x
    have h : |(l - 1) * w x| ≤ |l - 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw1 x)
    have e : -(l * w x - w x) = -((l - 1) * w x) := by ring
    rw [e]; exact le_trans (neg_le_abs _) h
  have h1 := pexp_mono P r hP _ _ hup n 1 x₀
  have h2 := pexp_mono P r hP _ _ hlo n 1 x₀
  rw [pexp_neg] at h2
  rw [hdiff] at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **The full chain.** `|P(L) - P(D)| ≤ E⁰|Λₙ - 1| ≤ √(E⁰Λₙ² - 1) ≤ √((1+η)ⁿ - 1)`,
stated with squares. -/
theorem selection_chain (P r : S → S → ℝ) (σ : S ≃ S) (w : S → ℝ) (η : ℝ) (x₀ : S)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hr : ∀ x, ∑ y, P x y * r x y = 1)
    (hη : ∀ x, ∑ y, P x y * (r x y - 1) ^ 2 ≤ η)
    (hPσ : ∀ x y, P (σ x) (σ y) = P x y) (hw : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    |expect (fun x y => P x y * r x y) w n x₀| ≤ pexp P r (fun l _ => |l - 1|) n 1 x₀
      ∧ (pexp P r (fun l _ => |l - 1|) n 1 x₀) ^ 2 ≤ lr2 P r n x₀ - 1
      ∧ lr2 P r n x₀ - 1 ≤ (1 + η) ^ n - 1 := by
  have hη0 : 0 ≤ η :=
    le_trans (Finset.sum_nonneg fun y _ => mul_nonneg (hP x₀ y) (sq_nonneg _)) (hη x₀)
  refine ⟨tv_bound P r σ w x₀ hP hPσ hw hw1 hx₀ n, tv_le_chi2 P r hP h1 hr n x₀, ?_⟩
  linarith [lr2_le P r η hP h1 hr hη hη0 n x₀]

end ChiralBound
