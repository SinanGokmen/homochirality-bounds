import ChiralBound.Fisher

/-!
# The slope bound is attained: equality case and the threshold (SPRT) mechanism

`pv_slope_bound` gives `slope² ≤ E⁰[# chiral events]`. Here we show it cannot be improved.

* `sens_eq_of_proportional`, `fisher_eq_of_proportional`: if the observable `w` is a martingale
  of the reference chain and the score increments are proportional to its increments,
  `ξ = κ (w(y) - w(x))` (the Kunita–Watanabe equality condition), then
  `sens = κ (E[w²] - w²)` and `fisher = κ² (E[w²] - w²)` exactly. From a state with `w = 0`
  this is equality in the Cauchy–Schwarz step `sens² ≤ fisher · E[w²]` (`kw_equality`).
* The threshold mechanism: a fair ±1 walk on `{-c, …, c}`, each step a chiral event that adds
  one L (+1) or one D (-1), absorbed when the lead reaches `±c`; then the leader wins.
  It is mirror symmetric (`walk_mirror`), and `threshold_attains_bound` shows
  `slope = E[#chiral]/c`, `slope² = E[#chiral] · (E[#chiral]/c²)`, and
  `1 - (1 - 1/c²)ⁿ ≤ E[#chiral]/c² ≤ 1`. So `slope² / E[#chiral] → 1` (`threshold_efficiency`):
  the bound is sharp.
-/

open Finset Filter Topology

namespace ChiralBound

section General

variable {S : Type*} [Fintype S]
variable (P ξ : S → S → ℝ) (w : S → ℝ) (κ : ℝ)

lemma expect_martingale (h : ∀ x, ∑ y, P x y * w y = w x) : ∀ n x, expect P w n x = w x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp only [expect, ih]; exact h x

lemma expect_const_sub (h1 : ∀ x, ∑ y, P x y = 1) (a : ℝ) (g : S → ℝ) :
    ∀ n x, expect P (fun y => a - g y) n x = a - expect P g n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [expect, ih, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

lemma expect_mono (hP : ∀ x y, 0 ≤ P x y) (g g' : S → ℝ) (hg : ∀ y, g y ≤ g' y) :
    ∀ n x, expect P g n x ≤ expect P g' n x := by
  intro n
  induction n with
  | zero => intro x; exact hg x
  | succ n ih =>
    intro x
    simp only [expect]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP x y)

/-- Equality case, slope: `sens = κ (E[w²] - w²)`. -/
theorem sens_eq_of_proportional
    (hmart : ∀ x, ∑ y, P x y * w y = w x)
    (hξ : ∀ x y, P x y * ξ x y = κ * (P x y * (w y - w x))) :
    ∀ n x, sens P ξ w n x = κ * (expect P (fun y => w y ^ 2) n x - w x ^ 2) := by
  intro n
  induction n with
  | zero => intro x; simp [sens, expect]
  | succ n ih =>
    intro x
    simp only [sens, expect, ih, expect_martingale P w hmart]
    have e : ∀ y, P x y * (ξ x y * w y + κ * (expect P (fun y => w y ^ 2) n y - w y ^ 2))
        = κ * (P x y * expect P (fun y => w y ^ 2) n y) - κ * w x * (P x y * w y) := by
      intro y
      linear_combination (w y) * hξ x y
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hmart]
    ring

/-- Equality case, Fisher information: `fisher = κ² (E[w²] - w²)`. -/
theorem fisher_eq_of_proportional (h1 : ∀ x, ∑ y, P x y = 1)
    (hmart : ∀ x, ∑ y, P x y * w y = w x)
    (hξ : ∀ x y, P x y * ξ x y = κ * (P x y * (w y - w x))) :
    ∀ n x, fisher P ξ n x = κ ^ 2 * (expect P (fun y => w y ^ 2) n x - w x ^ 2) := by
  have hsq : ∀ x y, P x y * ξ x y ^ 2 = κ ^ 2 * (P x y * (w y - w x) ^ 2) := by
    intro x y
    by_cases hp : P x y = 0
    · simp [hp]
    · have h := hξ x y
      have hx : ξ x y = κ * (w y - w x) := by
        apply mul_left_cancel₀ hp
        linear_combination h
      rw [hx]; ring
  intro n
  induction n with
  | zero => intro x; simp [fisher, expect]
  | succ n ih =>
    intro x
    simp only [fisher, expect, ih]
    have e : ∀ y, P x y * (ξ x y ^ 2 + κ ^ 2 * (expect P (fun y => w y ^ 2) n y - w y ^ 2))
        = κ ^ 2 * (P x y * expect P (fun y => w y ^ 2) n y)
          - 2 * κ ^ 2 * w x * (P x y * w y) + κ ^ 2 * w x ^ 2 * P x y := by
      intro y
      linear_combination hsq x y
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmart, h1]
    ring

/-- **Kunita–Watanabe equality.** From a state with `w = 0`, under the proportionality
condition the Cauchy–Schwarz step of the slope bound is an equality. -/
theorem kw_equality (h1 : ∀ x, ∑ y, P x y = 1)
    (hmart : ∀ x, ∑ y, P x y * w y = w x)
    (hξ : ∀ x y, P x y * ξ x y = κ * (P x y * (w y - w x))) (x₀ : S) (hw0 : w x₀ = 0)
    (n : ℕ) :
    sens P ξ w n x₀ ^ 2 = fisher P ξ n x₀ * expect P (fun y => w y ^ 2) n x₀ := by
  rw [sens_eq_of_proportional P ξ w κ hmart hξ n x₀,
    fisher_eq_of_proportional P ξ w κ h1 hmart hξ n x₀, hw0]
  ring

end General

/-! ## The threshold walk on `{-c, …, c}` -/

section Walk

variable (c : ℕ)

/-- Index `i : Fin (2c+1)` stands for the lead `l - d = i - c`. -/
abbrev WS := Fin (2 * c + 1)

/-- Not yet decided: the lead is strictly inside `(-c, c)`. -/
def interior (i : WS c) : Prop := 0 < i.val ∧ i.val < 2 * c

instance (i : WS c) : Decidable (interior c i) := by unfold interior; infer_instance

/-- One more L. -/
def up (i : WS c) : WS c := ⟨min (i.val + 1) (2 * c), by have := i.isLt; omega⟩

/-- One more D. -/
def dn (i : WS c) : WS c := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Reference kernel: fair ±1 steps inside, absorbing at `±c`. -/
noncomputable def wP (i j : WS c) : ℝ :=
  if interior c i then (if j = up c i then 1 / 2 else 0) + (if j = dn c i then 1 / 2 else 0)
  else (if j = i then 1 else 0)

/-- Chirality sign of a step: `+1` (makes L), `-1` (makes D), `0` (absorbed, no event). -/
noncomputable def wS (i j : WS c) : ℝ :=
  if interior c i then (if j = up c i then 1 else 0) - (if j = dn c i then 1 else 0) else 0

/-- Committed outcome: `w = (i - c)/c`, equal to `±1` when absorbed. -/
noncomputable def wW (i : WS c) : ℝ := ((i.val : ℝ) - c) / c

/-- Racemic start: lead `0`. -/
def center : WS c := ⟨c, by omega⟩

variable {c}

lemma up_ne_dn {i : WS c} (hi : interior c i) : up c i ≠ dn c i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [up, dn] at h'
  obtain ⟨h0, h2⟩ := hi
  omega

lemma val_up {i : WS c} (hi : interior c i) : (up c i).val = i.val + 1 := by
  simp only [up]; obtain ⟨_, h2⟩ := hi; omega

lemma val_dn (i : WS c) : (dn c i).val = i.val - 1 := by
  simp only [dn]

lemma sum_wP (i : WS c) (f : WS c → ℝ) :
    ∑ j, wP c i j * f j = if interior c i then (f (up c i) + f (dn c i)) / 2 else f i := by
  unfold wP
  split_ifs with h
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma wP_nonneg (i j : WS c) : 0 ≤ wP c i j := by
  unfold wP; split_ifs <;> norm_num

lemma wP_sum (i : WS c) : ∑ j, wP c i j = 1 := by
  have h := sum_wP i (fun _ => 1)
  simp only [mul_one] at h
  rw [h]; split_ifs <;> norm_num

lemma wW_up (hc : 1 ≤ c) {i : WS c} (hi : interior c i) : wW c (up c i) = wW c i + 1 / c := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  unfold wW; rw [val_up hi]; push_cast; field_simp; ring

lemma wW_dn (hc : 1 ≤ c) {i : WS c} (hi : interior c i) : wW c (dn c i) = wW c i - 1 / c := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have h1 : 1 ≤ i.val := hi.1
  unfold wW; rw [val_dn i, Nat.cast_sub h1]; push_cast; field_simp; ring

lemma wW_mart (hc : 1 ≤ c) (i : WS c) : ∑ j, wP c i j * wW c j = wW c i := by
  rw [sum_wP]
  split_ifs with h
  · rw [wW_up hc h, wW_dn hc h]; ring
  · rfl

lemma wS_up {i : WS c} (hi : interior c i) : wS c i (up c i) = 1 := by
  simp [wS, hi, up_ne_dn hi]

lemma wS_dn {i : WS c} (hi : interior c i) : wS c i (dn c i) = -1 := by
  simp [wS, hi, (up_ne_dn hi).symm]

lemma msign_walk (i : WS c) : msign (wP c) (wS c) i = 0 := by
  unfold msign
  rw [sum_wP]
  split_ifs with h
  · rw [wS_up h, wS_dn h]; ring
  · simp [wS, h]

lemma pvScore_walk : pvScore (wP c) (wS c) = wS c := by
  funext i j; simp [pvScore, msign_walk]

lemma walk_proportional (hc : 1 ≤ c) (i j : WS c) :
    wP c i j * wS c i j = (c : ℝ) * (wP c i j * (wW c j - wW c i)) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  by_cases h : interior c i
  · by_cases hu : j = up c i
    · subst hu
      rw [wS_up h, wW_up hc h]
      field_simp
      ring
    · by_cases hd : j = dn c i
      · subst hd
        rw [wS_dn h, wW_dn hc h]
        field_simp
        ring
      · simp [wP, h, hu, hd]
  · simp only [wS, wP, h, ite_false]
    by_cases hj : j = i
    · subst hj; ring
    · simp [hj]

lemma walk_chiral_rate (i : WS c) :
    ∑ j, wP c i j * wS c i j ^ 2 = if interior c i then 1 else 0 := by
  rw [sum_wP]
  split_ifs with h
  · rw [wS_up h, wS_dn h]; norm_num
  · simp [wS, h]

lemma wW_sq_le_one (hc : 1 ≤ c) (i : WS c) : wW c i ^ 2 ≤ 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hi : (i.val : ℝ) ≤ 2 * c := by exact_mod_cast (by have := i.isLt; omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold wW
  rw [div_pow, div_le_one (by positivity)]
  nlinarith

lemma wW_sq_boundary (hc : 1 ≤ c) {i : WS c} (hi : ¬ interior c i) : wW c i ^ 2 = 1 := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  unfold interior at hi
  have hlt := i.isLt
  have h : i.val = 0 ∨ i.val = 2 * c := by omega
  unfold wW
  rcases h with h | h
  · rw [h]; field_simp; ring
  · rw [h]; push_cast; field_simp; ring

lemma one_sub_wW_sq_le (hc : 1 ≤ c) (i : WS c) :
    1 - wW c i ^ 2 ≤ if interior c i then 1 else 0 := by
  split_ifs with h
  · linarith [sq_nonneg (wW c i)]
  · rw [wW_sq_boundary hc h]; norm_num

lemma wW_center : wW c (center c) = 0 := by simp [wW, center]

/-! ### Mirror symmetry of the walk (`L ↔ D` is `i ↦ 2c - i`) -/

lemma interior_rev (i : WS c) : interior c (Fin.rev i) ↔ interior c i := by
  unfold interior; rw [Fin.val_rev]; have := i.isLt; omega

lemma up_rev {i : WS c} (hi : interior c i) : up c (Fin.rev i) = Fin.rev (dn c i) := by
  ext; simp only [up, dn, Fin.val_rev]; obtain ⟨h0, h2⟩ := hi; have := i.isLt; omega

lemma dn_rev {i : WS c} (hi : interior c i) : dn c (Fin.rev i) = Fin.rev (up c i) := by
  ext; simp only [up, dn, Fin.val_rev]; obtain ⟨h0, h2⟩ := hi; have := i.isLt; omega

/-- The threshold walk is a mirror-symmetric reference chain. -/
theorem walk_mirror (i j : WS c) :
    wP c (Fin.revPerm i) (Fin.revPerm j) = wP c i j ∧
    wW c (Fin.revPerm i) = -wW c i := by
  simp only [Fin.revPerm_apply]
  constructor
  · unfold wP
    by_cases h : interior c i
    · have h' : interior c (Fin.rev i) := (interior_rev i).mpr h
      simp only [h', h, ↓reduceIte, up_rev h, dn_rev h]
      simp only [Fin.rev_inj]
      ring
    · have h' : ¬ interior c (Fin.rev i) := fun h'' => h ((interior_rev i).mp h'')
      simp only [h', h, ↓reduceIte]
      simp only [Fin.rev_inj]
  · unfold wW; rw [Fin.val_rev]
    have := i.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma center_fixed : Fin.revPerm (center c) = center c := by
  ext; simp [center, Fin.val_rev]; omega

/-! ### The walk saturates the slope bound -/

/-- Probability of being undecided at step `n`. -/
noncomputable def undecided (n : ℕ) (x : WS c) : ℝ :=
  expect (wP c) (fun i => if interior c i then 1 else 0) n x

lemma count_succ : ∀ n x, chiralCount (wP c) (wS c) (n + 1) x
    = chiralCount (wP c) (wS c) n x + undecided n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [chiralCount, add_zero, zero_add, undecided, expect]
    exact walk_chiral_rate x
  | succ n ih =>
    intro x
    have e : ∀ y, wP c x y * (wS c x y ^ 2 + chiralCount (wP c) (wS c) (n + 1) y)
        = wP c x y * (wS c x y ^ 2 + chiralCount (wP c) (wS c) n y)
          + wP c x y * undecided n y := by
      intro y; rw [ih]; ring
    rw [chiralCount, Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib]
    rfl

/-- **The threshold (SPRT) mechanism attains the slope bound.** With `N = E⁰[# chiral events]`
after `n` steps from the racemic start: `slope = N/c`, `slope² = N · (N/c²)`, and
`1 - (1 - 1/c²)ⁿ ≤ N/c² ≤ 1`. -/
theorem threshold_attains_bound (hc : 1 ≤ c) (n : ℕ) :
    sens (wP c) (pvScore (wP c) (wS c)) (wW c) n (center c)
        = chiralCount (wP c) (wS c) n (center c) / c ∧
    sens (wP c) (pvScore (wP c) (wS c)) (wW c) n (center c) ^ 2
        = chiralCount (wP c) (wS c) n (center c) * (chiralCount (wP c) (wS c) n (center c) / c ^ 2) ∧
    1 - (1 - 1 / (c : ℝ) ^ 2) ^ n ≤ chiralCount (wP c) (wS c) n (center c) / c ^ 2 ∧
    chiralCount (wP c) (wS c) n (center c) / c ^ 2 ≤ 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 := wP_sum (c := c)
  have hmart := wW_mart hc
  have hprop := walk_proportional hc
  rw [pvScore_walk]
  -- E⁰[w(Xₙ)²] at the centre
  set E : ℕ → ℝ := fun n => expect (wP c) (fun y => wW c y ^ 2) n (center c) with hE
  have hsens : ∀ n, sens (wP c) (wS c) (wW c) n (center c) = c * E n := by
    intro n
    rw [sens_eq_of_proportional (wP c) (wS c) (wW c) c hmart hprop n, wW_center]; simp [hE]
  have hcount : ∀ n, chiralCount (wP c) (wS c) n (center c) = c ^ 2 * E n := by
    intro n
    have hf := fisher_eq_of_proportional (wP c) (wS c) (wW c) c h1 hmart hprop n (center c)
    have hfc : fisher (wP c) (wS c) n (center c) = chiralCount (wP c) (wS c) n (center c) := by
      have e : ∀ m x, fisher (wP c) (wS c) m x = chiralCount (wP c) (wS c) m x := by
        intro m
        induction m with
        | zero => intro x; simp [fisher, chiralCount]
        | succ m ihm => intro x; simp only [fisher, chiralCount, ihm]
      exact e n (center c)
    rw [← hfc, hf, wW_center]; simp [hE]
  have hratio : ∀ n, chiralCount (wP c) (wS c) n (center c) / c ^ 2 = E n := by
    intro n; rw [hcount]; field_simp
  have hE1 : ∀ n, E n ≤ 1 := fun n =>
    expect_le_one (wP c) _ wP_nonneg h1 (fun y => wW_sq_le_one hc y) n (center c)
  -- 1 - E n ≤ undecided n
  have hgap : ∀ n, 1 - E n ≤ undecided n (center c) := by
    intro n
    have h := expect_mono (wP c) wP_nonneg (fun y => 1 - wW c y ^ 2)
      (fun i => if interior c i then 1 else 0) (one_sub_wW_sq_le hc) n (center c)
    rw [expect_const_sub (wP c) h1 1 (fun y => wW c y ^ 2)] at h
    exact h
  -- geometric approach to 1
  have hgeo : ∀ n, 1 - E n ≤ (1 - 1 / (c : ℝ) ^ 2) ^ n := by
    intro n
    induction n with
    | zero => simp [hE, expect, wW_center]
    | succ n ih =>
      have hs : E (n + 1) = E n + undecided n (center c) / c ^ 2 := by
        have := count_succ (c := c) n (center c)
        rw [hcount, hcount] at this
        field_simp
        linarith
      have hq : 0 ≤ 1 - 1 / (c : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      have hc2 : 0 < (c : ℝ) ^ 2 := by positivity
      calc 1 - E (n + 1) = (1 - E n) - undecided n (center c) / c ^ 2 := by rw [hs]; ring
        _ ≤ (1 - E n) - (1 - E n) / c ^ 2 := by
            have := hgap n
            have : (1 - E n) / c ^ 2 ≤ undecided n (center c) / c ^ 2 :=
              div_le_div_of_nonneg_right this hc2.le
            linarith
        _ = (1 - E n) * (1 - 1 / (c : ℝ) ^ 2) := by field_simp
        _ ≤ (1 - 1 / (c : ℝ) ^ 2) ^ n * (1 - 1 / (c : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right ih hq
        _ = (1 - 1 / (c : ℝ) ^ 2) ^ (n + 1) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsens, hcount]; field_simp
  · rw [hsens, hcount]; field_simp
  · rw [hratio]; linarith [hgeo n]
  · rw [hratio]; exact hE1 n

/-- **Sharpness.** The efficiency `slope² / E⁰[# chiral events]` of the threshold mechanism
tends to `1`: no constant smaller than `1` can replace it in `pv_slope_bound`. -/
theorem threshold_efficiency (hc : 1 ≤ c) :
    Tendsto (fun n => chiralCount (wP c) (wS c) n (center c) / c ^ 2) atTop (𝓝 1) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq0 : 0 ≤ 1 - 1 / (c : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hq1 : 1 - 1 / (c : ℝ) ^ 2 < 1 := by
    have : 0 < 1 / (c : ℝ) ^ 2 := by positivity
    linarith
  have hlow : Tendsto (fun n : ℕ => 1 - (1 - 1 / (c : ℝ) ^ 2) ^ n) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_sub (1 : ℝ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n; exact (threshold_attains_bound hc n).2.2.1
  · intro n; exact (threshold_attains_bound hc n).2.2.2

end Walk

end ChiralBound
