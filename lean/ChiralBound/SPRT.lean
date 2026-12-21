import ChiralBound.Tight
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The threshold mechanism at finite bias: `P(L) - P(D) → tanh(c · artanh ε)`

`Tight.lean` shows that the threshold walk attains the slope bound as `ε → 0`. Here the bias is
finite. With the parity-violating tilt every L-step has weight `(1+ε)/2` and every D-step
`(1-ε)/2` (this is `pvRatio` of `Basic.lean`; the walk has mean chirality sign `0`).

* `hh` (gambler's ruin): with `r = (1-ε)/(1+ε)`, `hh(i) = (2rⁱ - r^{2c} - 1)/(r^{2c} - 1)` is
  harmonic for the tilted walk, equals `-1` at `i = 0` and `+1` at `i = 2c`, and
  `hh(center) = ((1+ε)ᶜ - (1-ε)ᶜ)/((1+ε)ᶜ + (1-ε)ᶜ)`.
* Wald identity: `E[lead after n steps] = ε · E[# chiral events]`, so `E[# chiral] ≤ c/|ε|` and
  the probability of being undecided after `n` steps is at most `c/(|ε| n)`.
* `sprt_rate`: `|P_ε(L) - P_ε(D) - value| ≤ 2c/(|ε| n)` after `n` steps.
* `sprt_finite_eps`: `P_ε(L) - P_ε(D) → ((1+ε)ᶜ - (1-ε)ᶜ)/((1+ε)ᶜ + (1-ε)ᶜ)`.
* `tanh_mul_artanh`: that value is `tanh(c · artanh ε)`.
-/

open Finset Filter Topology

namespace ChiralBound

section General

variable {S : Type*} [Fintype S] (K : S → S → ℝ)

lemma expect_sub (g g' : S → ℝ) :
    ∀ n x, expect K (fun y => g y - g' y) n x = expect K g n x - expect K g' n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [expect, ih, mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (a : ℝ) (g : S → ℝ) :
    ∀ n x, expect K (fun y => a * g y) n x = a * expect K g n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [expect, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma abs_expect_le (hK : ∀ x y, 0 ≤ K x y) (g : S → ℝ) :
    ∀ n x, |expect K g n x| ≤ expect K (fun y => |g y|) n x := by
  intro n
  induction n with
  | zero => intro x; exact le_rfl
  | succ n ih =>
    intro x
    simp only [expect]
    calc |∑ y, K x y * expect K g n y| ≤ ∑ y, |K x y * expect K g n y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, K x y * |expect K g n y| :=
          Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hK x y)]
      _ ≤ ∑ y, K x y * expect K (fun y => |g y|) n y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK x y)

lemma expect_const (h1 : ∀ x, ∑ y, K x y = 1) (B : ℝ) :
    ∀ n x, expect K (fun _ => B) n x = B := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp only [expect, ih, ← Finset.sum_mul, h1, one_mul]

lemma abs_expect_le_bound (hK : ∀ x y, 0 ≤ K x y) (h1 : ∀ x, ∑ y, K x y = 1) (g : S → ℝ)
    (B : ℝ) (hg : ∀ y, |g y| ≤ B) (n : ℕ) (x : S) : |expect K g n x| ≤ B := by
  calc |expect K g n x| ≤ expect K (fun y => |g y|) n x := abs_expect_le K hK g n x
    _ ≤ expect K (fun _ => B) n x := expect_mono K hK _ _ hg n x
    _ = B := expect_const K h1 B n x

/-- Forward decomposition of the event count. -/
lemma chiralCount_succ (s : S → S → ℝ) (a : S → ℝ) (ha : ∀ x, ∑ y, K x y * s x y ^ 2 = a x) :
    ∀ n x, chiralCount K s (n + 1) x = chiralCount K s n x + expect K a n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [chiralCount, add_zero, zero_add, expect]
    exact ha x
  | succ n ih =>
    intro x
    have e : ∀ y, K x y * (s x y ^ 2 + chiralCount K s (n + 1) y)
        = K x y * (s x y ^ 2 + chiralCount K s n y) + K x y * expect K a n y := by
      intro y; rw [ih]; ring
    rw [chiralCount, Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib]
    rfl

/-- A superharmonic function decreases along the chain. -/
lemma expect_succ_le (hK : ∀ x y, 0 ≤ K x y) (g : S → ℝ) (hsup : ∀ x, ∑ y, K x y * g y ≤ g x) :
    ∀ n x, expect K g (n + 1) x ≤ expect K g n x := by
  intro n
  induction n with
  | zero => intro x; simp only [expect]; exact hsup x
  | succ n ih =>
    intro x
    show ∑ y, K x y * expect K g (n + 1) y ≤ ∑ y, K x y * expect K g n y
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK x y)

end General

section Tilted

variable {c : ℕ}

/-- The parity-violating tilt of the threshold walk (`P · pvRatio`). -/
noncomputable def wQ (ε : ℝ) (i j : WS c) : ℝ := wP c i j * pvRatio (wP c) (wS c) ε i j

lemma pvRatio_walk (ε : ℝ) (i j : WS c) : pvRatio (wP c) (wS c) ε i j = 1 + wS c i j * ε := by
  have h := msign_walk (c := c) i
  unfold msign at h
  unfold pvRatio
  rw [h]; simp

lemma sum_wQ (ε : ℝ) (i : WS c) (f : WS c → ℝ) :
    ∑ j, wQ ε i j * f j
      = if interior c i then ((1 + ε) * f (up c i) + (1 - ε) * f (dn c i)) / 2 else f i := by
  have h := sum_wP i (fun j => (1 + wS c i j * ε) * f j)
  have e : ∑ j, wQ ε i j * f j = ∑ j, wP c i j * ((1 + wS c i j * ε) * f j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wQ, pvRatio_walk]; ring
  rw [e, h]
  split_ifs with hi
  · rw [wS_up hi, wS_dn hi]; ring
  · simp [wS, hi]

lemma abs_wS_le (i j : WS c) : |wS c i j| ≤ 1 := by
  unfold wS; split_ifs <;> norm_num

lemma wQ_nonneg {ε : ℝ} (hε : |ε| ≤ 1) (i j : WS c) : 0 ≤ wQ ε i j := by
  rw [wQ, pvRatio_walk]
  apply mul_nonneg (wP_nonneg i j)
  have h : |wS c i j * ε| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_wS_le i j, abs_nonneg ε, abs_nonneg (wS c i j)]
  linarith [neg_abs_le (wS c i j * ε)]

lemma wQ_sum (ε : ℝ) (i : WS c) : ∑ j, wQ ε i j = 1 := by
  have h := sum_wQ ε i (fun _ => 1)
  simp only [mul_one] at h
  rw [h]; split_ifs <;> ring

lemma wQ_chiral_rate (ε : ℝ) (i : WS c) :
    ∑ j, wQ ε i j * wS c i j ^ 2 = if interior c i then 1 else 0 := by
  rw [sum_wQ]
  split_ifs with h
  · rw [wS_up h, wS_dn h]; ring
  · simp [wS, h]

/-- The lead `l - d`. -/
noncomputable def lead (i : WS c) : ℝ := (i.val : ℝ) - c

lemma wQ_drift (ε : ℝ) (i : WS c) :
    ∑ j, wQ ε i j * lead j = lead i + ε * (if interior c i then 1 else 0) := by
  rw [sum_wQ]
  split_ifs with h
  · unfold lead
    rw [val_up h, val_dn i, Nat.cast_sub h.1]
    push_cast; ring
  · ring

lemma wQ_undecided_sup {ε : ℝ} (hε : |ε| ≤ 1) (i : WS c) :
    ∑ j, wQ ε i j * (if interior c j then (1 : ℝ) else 0) ≤ if interior c i then 1 else 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hε
  rw [sum_wQ]
  split_ifs with h hu' hd hd <;> nlinarith

lemma abs_lead_le (i : WS c) : |lead i| ≤ c := by
  unfold lead
  have hi : (i.val : ℝ) ≤ 2 * c := by exact_mod_cast (by have := i.isLt; omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

lemma lead_center : lead (center c) = 0 := by simp [lead, center]

/-- **Wald identity.** `E_ε[lead after n steps] = lead + ε · E_ε[# chiral events]`. -/
lemma wald (ε : ℝ) : ∀ n x, expect (wQ ε) lead n x = lead x + ε * chiralCount (wQ ε) (wS c) n x := by
  intro n
  induction n with
  | zero => intro x; simp [expect, chiralCount]
  | succ n ih =>
    intro x
    simp only [expect, ih, chiralCount]
    have e : ∀ y, wQ ε x y * (lead y + ε * chiralCount (wQ ε) (wS c) n y)
        = wQ ε x y * lead y + ε * (wQ ε x y * chiralCount (wQ ε) (wS c) n y) := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, ← Finset.mul_sum,
      wQ_drift]
    have e2 : ∑ y, wQ ε x y * (wS c x y ^ 2 + chiralCount (wQ ε) (wS c) n y)
        = ∑ y, wQ ε x y * wS c x y ^ 2 + ∑ y, wQ ε x y * chiralCount (wQ ε) (wS c) n y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2, wQ_chiral_rate]
    ring

/-- Probability of still being undecided after `n` tilted steps. -/
noncomputable def undecidedQ (ε : ℝ) (n : ℕ) (x : WS c) : ℝ :=
  expect (wQ ε) (fun i => if interior c i then 1 else 0) n x

/-- **The tilted walk decides.** `P_ε(undecided after n steps) ≤ c/(|ε| n)`. -/
lemma undecided_le {ε : ℝ} (hε : |ε| ≤ 1) (hε0 : ε ≠ 0) (n : ℕ) :
    (n : ℝ) * undecidedQ ε n (center c) ≤ c / |ε| := by
  have hK := wQ_nonneg (c := c) hε
  have h1 := wQ_sum (c := c) ε
  have hcount := chiralCount_succ (wQ ε) (wS c) _ (wQ_chiral_rate (c := c) ε)
  have hmono := expect_succ_le (wQ ε) hK _ (wQ_undecided_sup (c := c) hε)
  -- n · und_n ≤ count_n
  have hnc : ∀ (m : ℕ) (x : WS c), (m : ℝ) * undecidedQ ε m x ≤ chiralCount (wQ ε) (wS c) m x := by
    intro m
    induction m with
    | zero => intro x; simp [chiralCount]
    | succ m ih =>
      intro x
      have hm := hmono m x
      have h0 : 0 ≤ undecidedQ ε (m + 1) x :=
        expect_nonneg (wQ ε) _ hK (fun i => by split_ifs <;> norm_num) _ x
      rw [hcount m x]
      unfold undecidedQ at *
      push_cast
      nlinarith [ih x]
  -- |ε| · count_n(center) ≤ c (Wald)
  have hw := wald (c := c) ε n (center c)
  rw [lead_center, zero_add] at hw
  have hb := abs_expect_le_bound (wQ ε) hK h1 lead c abs_lead_le n (center c)
  rw [hw, abs_mul] at hb
  have hcnt0 : 0 ≤ chiralCount (wQ ε) (wS c) n (center c) := by
    have := hnc n (center c)
    have h0 : 0 ≤ undecidedQ ε n (center c) :=
      expect_nonneg (wQ ε) _ hK (fun i => by split_ifs <;> norm_num) _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg hcnt0] at hb
  have hpos : 0 < |ε| := abs_pos.mpr hε0
  rw [le_div_iff₀ hpos]
  have h1' := mul_le_mul_of_nonneg_right (hnc n (center c)) (abs_nonneg ε)
  nlinarith [h1', hb]

/-! ### Gambler's ruin -/

/-- `r = (1-ε)/(1+ε)`. -/
noncomputable def ratio (ε : ℝ) : ℝ := (1 - ε) / (1 + ε)

/-- Probability of `L` winning minus probability of `D` winning, from state `i` (exact). -/
noncomputable def hh (ε : ℝ) (i : WS c) : ℝ :=
  (2 * ratio ε ^ i.val - ratio ε ^ (2 * c) - 1) / (ratio ε ^ (2 * c) - 1)

lemma ratio_pos {ε : ℝ} (hε : |ε| < 1) : 0 < ratio ε := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hε
  unfold ratio; apply div_pos <;> linarith

lemma ratio_ne_one {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) : ratio ε ≠ 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hε
  unfold ratio
  rw [Ne, div_eq_one_iff_eq (by linarith)]
  intro h; apply hε0; linarith

lemma ratio_pow_ne_one (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) :
    ratio ε ^ (2 * c) ≠ 1 := by
  rw [Ne, pow_eq_one_iff_of_nonneg (ratio_pos hε).le (by omega)]
  exact ratio_ne_one hε hε0

lemma hh_harmonic (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) (i : WS c) :
    ∑ j, wQ ε i j * hh ε j = hh ε i := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hε
  have hR := sub_ne_zero.mpr (ratio_pow_ne_one hc hε hε0)
  have ha : 1 + ε ≠ 0 := by intro h; linarith
  rw [sum_wQ]
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by have := h.1; omega⟩
    have hup : (up c i).val = m + 2 := by rw [val_up h, hm]
    have hdn : (dn c i).val = m := by rw [val_dn i, hm]; rfl
    have hr : (1 + ε) * ratio ε = 1 - ε := by unfold ratio; field_simp
    have key : (1 + ε) * ratio ε ^ (m + 2) + (1 - ε) * ratio ε ^ m = 2 * ratio ε ^ (m + 1) := by
      linear_combination (ratio ε ^ (m + 1) - ratio ε ^ m) * hr
    unfold hh
    rw [hup, hdn, hm]
    linear_combination (ratio ε ^ (2 * c) - 1)⁻¹ * key
  · rfl

lemma hh_bottom {ε : ℝ} (hc : 1 ≤ c) (hε : |ε| < 1) (hε0 : ε ≠ 0) (i : WS c) (hi : i.val = 0) :
    hh ε i = -1 := by
  have hR := sub_ne_zero.mpr (ratio_pow_ne_one hc hε hε0)
  unfold hh; rw [hi, pow_zero]; field_simp; ring

lemma hh_top {ε : ℝ} (hc : 1 ≤ c) (hε : |ε| < 1) (hε0 : ε ≠ 0) (i : WS c) (hi : i.val = 2 * c) :
    hh ε i = 1 := by
  have hR := sub_ne_zero.mpr (ratio_pow_ne_one hc hε hε0)
  unfold hh; rw [hi]; field_simp; ring

lemma abs_hh_le (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) (i : WS c) : |hh ε i| ≤ 1 := by
  have hr := ratio_pos hε
  have hi : i.val ≤ 2 * c := by have := i.isLt; omega
  have key : hh ε i = -1 + 2 * ((ratio ε ^ i.val - 1) / (ratio ε ^ (2 * c) - 1)) := by
    have hR := sub_ne_zero.mpr (ratio_pow_ne_one hc hε hε0)
    unfold hh; field_simp; ring
  set r := ratio ε
  have ht : 0 ≤ (r ^ i.val - 1) / (r ^ (2 * c) - 1) ∧ (r ^ i.val - 1) / (r ^ (2 * c) - 1) ≤ 1 := by
    rcases lt_or_gt_of_ne (ratio_ne_one hε hε0) with hlt | hgt
    · have h1 : r ^ (2 * c) ≤ r ^ i.val := pow_le_pow_of_le_one hr.le hlt.le hi
      have h2 : r ^ i.val ≤ 1 := pow_le_one₀ hr.le hlt.le
      have h3 : r ^ (2 * c) < 1 := pow_lt_one₀ hr.le hlt (by omega)
      constructor
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rw [div_le_one_of_neg (by linarith)]; linarith
    · have h1 : r ^ i.val ≤ r ^ (2 * c) := pow_le_pow_right₀ hgt.le hi
      have h2 : 1 ≤ r ^ i.val := one_le_pow₀ hgt.le
      have h3 : 1 < r ^ (2 * c) := one_lt_pow₀ hgt (by omega)
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
  rw [key, abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma wW_sub_hh_le (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) (i : WS c) :
    |wW c i - hh ε i| ≤ 2 * (if interior c i then 1 else 0) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  split_ifs with h
  · have h1 : |wW c i| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (wW_sq_le_one hc i)
    calc |wW c i - hh ε i| ≤ |wW c i| + |hh ε i| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 (abs_hh_le hc hε hε0 i)
      _ = 2 * 1 := by ring
  · unfold interior at h
    have hlt := i.isLt
    rcases (show i.val = 0 ∨ i.val = 2 * c by omega) with h0 | h2
    · rw [hh_bottom hc hε hε0 i h0]
      unfold wW; rw [h0]; field_simp; simp
    · rw [hh_top hc hε hε0 i h2]
      unfold wW; rw [h2]; push_cast; field_simp; ring_nf; simp

lemma hh_center (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) :
    hh ε (center c) = ((1 + ε) ^ c - (1 - ε) ^ c) / ((1 + ε) ^ c + (1 - ε) ^ c) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hε
  have ha : 0 < 1 + ε := by linarith
  have hb : 0 < 1 - ε := by linarith
  have hR := sub_ne_zero.mpr (ratio_pow_ne_one hc hε hε0)
  have hsum : 0 < (1 + ε) ^ c + (1 - ε) ^ c := by positivity
  have hrc : ratio ε ^ c ≠ 1 := by
    rw [Ne, pow_eq_one_iff_of_nonneg (ratio_pos hε).le (by omega)]; exact ratio_ne_one hε hε0
  have hrc1 : ratio ε ^ c - 1 ≠ 0 := sub_ne_zero.mpr hrc
  have hrc2 : ratio ε ^ c + 1 ≠ 0 := by have := pow_pos (ratio_pos hε) c; linarith
  unfold hh center
  simp only
  have e : ratio ε ^ (2 * c) = (ratio ε ^ c) ^ 2 := by ring
  rw [e]
  have e2 : (2 * ratio ε ^ c - (ratio ε ^ c) ^ 2 - 1) / ((ratio ε ^ c) ^ 2 - 1)
      = (1 - ratio ε ^ c) / (1 + ratio ε ^ c) := by
    have h3 : (ratio ε ^ c) ^ 2 - 1 = (ratio ε ^ c - 1) * (ratio ε ^ c + 1) := by ring
    rw [h3, div_eq_div_iff (mul_ne_zero hrc1 hrc2) (by linarith [pow_pos (ratio_pos hε) c])]
    ring
  rw [e2]
  unfold ratio
  rw [div_pow]
  have hac : (0 : ℝ) < (1 + ε) ^ c := pow_pos ha c
  field_simp

/-- **Rate.** After `n` steps the threshold mechanism has
`|P_ε(L) - P_ε(D) - hh(center)| ≤ 2c / (|ε| n)`. -/
theorem sprt_rate (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    |expect (wQ ε) (wW c) n (center c) - hh ε (center c)| ≤ 2 * c / (|ε| * n) := by
  have hε1 : |ε| ≤ 1 := hε.le
  have hK := wQ_nonneg (c := c) hε1
  have hmart := expect_martingale (wQ ε) (hh ε) (hh_harmonic hc hε hε0) n (center c)
  rw [← hmart, ← expect_sub]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < |ε| := abs_pos.mpr hε0
  calc |expect (wQ ε) (fun y => wW c y - hh ε y) n (center c)|
      ≤ expect (wQ ε) (fun y => |wW c y - hh ε y|) n (center c) := abs_expect_le _ hK _ n _
    _ ≤ expect (wQ ε) (fun y => 2 * (if interior c y then 1 else 0)) n (center c) :=
        expect_mono _ hK _ _ (wW_sub_hh_le hc hε hε0) n _
    _ = 2 * undecidedQ ε n (center c) := by rw [expect_const_mul]; rfl
    _ ≤ 2 * c / (|ε| * n) := by
        have h := undecided_le (c := c) hε1 hε0 n
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hpos] at h
        nlinarith

/-- **Finite-bias selection of the threshold (SPRT) mechanism.**
`P_ε(L wins) - P_ε(D wins) → ((1+ε)ᶜ - (1-ε)ᶜ)/((1+ε)ᶜ + (1-ε)ᶜ)` for every `|ε| < 1`. -/
theorem sprt_finite_eps (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) :
    Tendsto (fun n => expect (fun x y => wP c x y * pvRatio (wP c) (wS c) ε x y) (wW c) n (center c))
      atTop (𝓝 (((1 + ε) ^ c - (1 - ε) ^ c) / ((1 + ε) ^ c + (1 - ε) ^ c))) := by
  change Tendsto (fun n => expect (wQ ε) (wW c) n (center c)) atTop _
  by_cases hε0 : ε = 0
  · subst hε0
    have hmart : ∀ i, ∑ j, wQ 0 i j * wW c j = wW c i := by
      intro i
      have e : ∀ j, wQ 0 i j = wP c i j := fun j => by rw [wQ, pvRatio_walk]; ring
      simp only [e]; exact wW_mart hc i
    have hconst : ∀ n, expect (wQ 0) (wW c) n (center c) = 0 := fun n => by
      rw [expect_martingale _ _ hmart, wW_center]
    simp only [hconst, add_zero, sub_zero, one_pow, sub_self, zero_div]
    exact tendsto_const_nhds
  · rw [← hh_center hc hε hε0]
    have hpos : 0 < |ε| := abs_pos.mpr hε0
    have hlim : Tendsto (fun n : ℕ => 2 * c / (|ε| * n)) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (2 * (c : ℝ) / |ε|)
      refine this.congr fun n => ?_
      rw [div_div]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact sprt_rate hc hε hε0 n hn

/-- The limit is `tanh(c · artanh ε)`. -/
theorem tanh_mul_artanh (c : ℕ) {ε : ℝ} (hε : |ε| < 1) :
    Real.tanh (c * Real.artanh ε) = ((1 + ε) ^ c - (1 - ε) ^ c) / ((1 + ε) ^ c + (1 - ε) ^ c) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hε
  have ha : 0 < 1 + ε := by linarith
  have hb : 0 < 1 - ε := by linarith
  set E := Real.exp (Real.artanh ε) with hEdef
  have hE2 : E ^ 2 = (1 + ε) / (1 - ε) := by
    rw [hEdef, Real.exp_artanh ⟨hl, hu⟩, Real.sq_sqrt (div_nonneg ha.le hb.le)]
  have hEc : 0 < E ^ c := pow_pos (Real.exp_pos _) c
  have key : (E ^ c) ^ 2 * (1 - ε) ^ c = (1 + ε) ^ c := by
    rw [← pow_mul, mul_comm c 2, pow_mul, hE2, div_pow]
    field_simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul]
  have hsum : 0 < (1 + ε) ^ c + (1 - ε) ^ c := by positivity
  rw [div_eq_div_iff (by positivity) hsum.ne']
  field_simp
  linear_combination (2 : ℝ) * key

/-- **Threshold mechanism, exact finite-bias law:** `P_ε(L) - P_ε(D) → tanh(c · artanh ε)`. -/
theorem sprt_tanh (hc : 1 ≤ c) {ε : ℝ} (hε : |ε| < 1) :
    Tendsto (fun n => expect (fun x y => wP c x y * pvRatio (wP c) (wS c) ε x y) (wW c) n (center c))
      atTop (𝓝 (Real.tanh (c * Real.artanh ε))) := by
  rw [tanh_mul_artanh c hε]
  exact sprt_finite_eps hc hε

end Tilted

end ChiralBound
