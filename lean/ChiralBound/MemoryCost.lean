import ChiralBound.Fisher
import ChiralBound.Equilibrium

/-!
# Memory costs dissipation

A finite Markov chain `P` is any mechanism: the molecules together with whatever memory or
readout machinery decides the outcome. `π` is its stationary law without parity violation (the
racemic steady state). Parity violation perturbs the kernel to first order as `P (1 + ε ξ)`,
and the decision is read as `w(Xₙ)` after `n` steps from `π`. The selection slope is
`Σₓ π x · sens P ξ w n x` (`lin_hasDerivAt`).

Write `F x y = π x P x y` for the probability flux, `traf = (F + Fᵀ)/2` for the traffic and
`curr = (F − Fᵀ)/2` for the probability current. `curr = 0` is detailed balance, i.e. zero
entropy production.

* `sens_add`: the slope is linear in the score.
* `sens_gibbs`: suppose the score moves the stationary law to `π (1 + ε h)`
  (Gibbs-compatible). Then the slope telescopes to `Σ π h (w − Pⁿ w)` for every `n`.
* `fisher_stat`: from the stationary start, the path Fisher information grows as
  `n · Σ π P ρ²`.
* `slope_split_bound`: split any score into a Gibbs-compatible part and a residual `ρ`. Then
  `|slope| ≤ 2 √(Σ π h²) + √(n · Σ π P ρ²)`.
* `vscore_mean`, `vscore_vertex`: parity violation as an energy (vertex) perturbation along the
  chirality `c` (off-diagonal score `(c y − c x)/2`, lazy diagonal). Its first-order effect on
  fluxes is `Σₓ F x y ξ x y = Σₓ traf x y (c y − c x)`.
* `vres_mean`, `vres_gibbs`: for such a perturbation, the residual
  `ρ x y = (c x − a) curr x y / F x y` makes the remainder Gibbs-compatible with `h = c − k`.
  It vanishes in detailed balance.
* `memory_cost_bound`:
  `|slope| ≤ 2 √Var_π(c) + √(n · Σ (c x − a)² curr² / F)`.
  The first term is the equilibrium listening count. Every bit beyond it is paid for by
  probability currents.
* `no_memory_without_current`: in detailed balance, `|slope| ≤ 2 √Var_π(c)` after any number of
  steps. Without dissipation a mechanism cannot remember past chiral events.
* `edge_dissipation`: for one edge, `curr²(1/F_xy + 1/F_yx) = (F_xy − F_yx) sinh(A)/2` with
  `A = log(F_xy/F_yx)`. This equals `σₑ · sinh(A)/(2A)`, where `σₑ = (F_xy − F_yx) A` is the
  edge entropy production. Near equilibrium it is `σₑ/2`.
* `sinh_le_mul_cosh`, `edge_dissipation_le`: the residual is at most `cosh(A)/2 · σₑ`.
-/

open Finset

namespace ChiralBound

section MemoryCost

variable {S : Type*} [Fintype S]

/-- **The slope is `sens`** for the first-order perturbation `P (1 + ε ξ)`. -/
theorem lin_hasDerivAt (P ξ : S → S → ℝ) (w : S → ℝ) : ∀ n x,
    HasDerivAt (fun ε => expect (fun x y => P x y * (1 + ε * ξ x y)) w n x)
      (sens P ξ w n x) 0 := by
  have h0 : (fun x y => P x y * (1 + 0 * ξ x y)) = P := by funext a b; simp
  intro n
  induction n with
  | zero => intro x; simp only [expect, sens]; exact hasDerivAt_const _ _
  | succ n ih =>
    intro x
    simp only [expect, sens]
    have hterm : ∀ y ∈ (Finset.univ : Finset S),
        HasDerivAt (fun ε => P x y * (1 + ε * ξ x y)
            * expect (fun x y => P x y * (1 + ε * ξ x y)) w n y)
          (P x y * (ξ x y * expect P w n y + sens P ξ w n y)) 0 := by
      intro y _
      have hr : HasDerivAt (fun ε : ℝ => 1 + ε * ξ x y) (ξ x y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ x y)).const_add 1
      have h := (hr.const_mul (P x y)).mul (ih y)
      have e0 : expect (fun x y => P x y * (1 + 0 * ξ x y)) w n y = expect P w n y := by
        rw [h0]
      convert h using 1
      rw [e0]
      ring
    exact HasDerivAt.fun_sum hterm

lemma sens_add (P ξ₁ ξ₂ : S → S → ℝ) (w : S → ℝ) :
    ∀ n x, sens P (fun x y => ξ₁ x y + ξ₂ x y) w n x = sens P ξ₁ w n x + sens P ξ₂ w n x := by
  intro n
  induction n with
  | zero => intro x; simp [sens]
  | succ n ih =>
    intro x
    simp only [sens, ih]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma mc_expect_neg (P : S → S → ℝ) (w : S → ℝ) :
    ∀ n x, expect P (fun z => -w z) n x = -expect P w n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [expect, ih, mul_neg, Finset.sum_neg_distrib]

lemma mc_abs_expect_le (P : S → S → ℝ) (w : S → ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (h1 : ∀ x, ∑ y, P x y = 1) (hw : ∀ x, |w x| ≤ 1) (n : ℕ) (x : S) :
    |expect P w n x| ≤ 1 := by
  have hu := expect_le_one P w hP h1 (fun z => (abs_le.mp (hw z)).2) n x
  have hl := expect_le_one P (fun z => -w z) hP h1
    (fun z => by linarith [(abs_le.mp (hw z)).1]) n x
  rw [mc_expect_neg] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- **Gibbs part telescopes.** If the score moves the stationary law to `π (1 + ε h)`, the slope
after `n` steps from `π` is `Σ π h w − Σ π h Pⁿw`. -/
lemma sens_gibbs (P ξ : S → S → ℝ) (π h w : S → ℝ) (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hg : ∀ y, ∑ x, π x * P x y * ξ x y = π y * h y - ∑ x, π x * h x * P x y) :
    ∀ n, ∑ x, π x * sens P ξ w n x
      = ∑ x, π x * h x * w x - ∑ x, π x * h x * expect P w n x := by
  intro n
  induction n with
  | zero => simp [sens, expect]
  | succ n ih =>
    have e1 : ∑ x, π x * sens P ξ w (n + 1) x
        = ∑ y, (∑ x, π x * P x y * ξ x y) * expect P w n y
          + ∑ y, (∑ x, π x * P x y) * sens P ξ w n y := by
      rw [← Finset.sum_add_distrib]
      simp only [sens, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ y, (π y * h y - ∑ x, π x * h x * P x y) * expect P w n y
        = ∑ y, π y * h y * expect P w n y - ∑ x, π x * h x * expect P w (n + 1) x := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp only [expect, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    simp only [hg, hπ]
    rw [e2, ih]
    ring

/-- From the stationary start the path Fisher information is `n` times the one-step value. -/
lemma fisher_stat (P ρ : S → S → ℝ) (π : S → ℝ) (hπ : ∀ y, ∑ x, π x * P x y = π y) :
    ∀ n : ℕ, ∑ x, π x * fisher P ρ n x = n * ∑ x, ∑ y, π x * P x y * ρ x y ^ 2 := by
  intro n
  induction n with
  | zero => simp [fisher]
  | succ n ih =>
    have e1 : ∑ x, π x * fisher P ρ (n + 1) x
        = ∑ x, ∑ y, π x * P x y * ρ x y ^ 2 + ∑ x, ∑ y, π x * P x y * fisher P ρ n y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [fisher, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, ∑ y, π x * P x y * fisher P ρ n y = ∑ y, π y * fisher P ρ n y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, hπ]
    rw [e1, e2, ih]
    push_cast
    ring

/-- Weighted Cauchy–Schwarz from pointwise bounds `s² ≤ f e`. -/
lemma wcs_pointwise (π s f e : S → ℝ) (hπ : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x, 0 ≤ e x) (hs : ∀ x, s x ^ 2 ≤ f x * e x) :
    (∑ x, π x * s x) ^ 2 ≤ (∑ x, π x * f x) * ∑ x, π x * e x := by
  have hpt : ∀ (t : ℝ) (x : S), 0 ≤ f x * (t * t) + 2 * s x * t + e x := by
    intro t x
    rcases (hf x).eq_or_lt with h0 | hpos
    · have hs0 : s x ^ 2 ≤ 0 := by have := hs x; rw [← h0] at this; simpa using this
      have hsx : s x = 0 := by nlinarith [sq_nonneg (s x)]
      rw [← h0, hsx]; linarith [he x]
    · have key : 0 ≤ f x * (f x * (t * t) + 2 * s x * t + e x) := by
        nlinarith [sq_nonneg (f x * t + s x), hs x]
      rcases lt_or_ge (f x * (t * t) + 2 * s x * t + e x) 0 with hneg | hok
      · nlinarith [mul_neg_of_pos_of_neg hpos hneg]
      · exact hok
  have hq : ∀ t : ℝ, 0 ≤ (∑ x, π x * f x) * (t * t) + 2 * (∑ x, π x * s x) * t
      + ∑ x, π x * e x := by
    intro t
    have h0 : 0 ≤ ∑ x, π x * (f x * (t * t) + 2 * s x * t + e x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (hpt t x)
    have ex : ∑ x, π x * (f x * (t * t) + 2 * s x * t + e x) = (∑ x, π x * f x) * (t * t)
        + 2 * (∑ x, π x * s x) * t + ∑ x, π x * e x := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-- **Split bound.** If the score `ξ` minus a residual `ρ` is Gibbs-compatible with density
`h`, then `|slope| ≤ 2 √(Σ π h²) + √(n Σ π P ρ²)`. -/
theorem slope_split_bound (P ξ ρ : S → S → ℝ) (π h w : S → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hρ : ∀ x, ∑ y, P x y * ρ x y = 0)
    (hg : ∀ y, ∑ x, π x * P x y * (ξ x y - ρ x y) = π y * h y - ∑ x, π x * h x * P x y)
    (hw : ∀ x, |w x| ≤ 1) (n : ℕ) :
    |∑ x, π x * sens P ξ w n x|
      ≤ 2 * Real.sqrt (∑ x, π x * h x ^ 2)
        + Real.sqrt (n * ∑ x, ∑ y, π x * P x y * ρ x y ^ 2) := by
  have eξ : (fun x y => (ξ x y - ρ x y) + ρ x y) = ξ := by funext a b; ring
  have hsplit : ∑ x, π x * sens P ξ w n x
      = ∑ x, π x * sens P (fun x y => ξ x y - ρ x y) w n x + ∑ x, π x * sens P ρ w n x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← sens_add P (fun x y => ξ x y - ρ x y) ρ w n x, eξ]
  -- Gibbs part
  have hG := sens_gibbs P (fun x y => ξ x y - ρ x y) π h w hπ hg n
  set G := ∑ x, π x * sens P (fun x y => ξ x y - ρ x y) w n x with hGdef
  have hGform : G = ∑ x, π x * h x * (w x - expect P w n x) := by
    rw [hG]
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hdiff : ∀ x, (w x - expect P w n x) ^ 2 ≤ 4 := by
    intro x
    have a1 := abs_le.mp (hw x)
    have a2 := abs_le.mp (mc_abs_expect_le P w hP h1 hw n x)
    nlinarith
  have hG2 : G ^ 2 ≤ 4 * ∑ x, π x * h x ^ 2 := by
    rw [hGform]
    have hcs := gibbs_wcs hπ0 h (fun x => w x - expect P w n x)
    have hsum : ∑ x, π x * (w x - expect P w n x) ^ 2 ≤ 4 := by
      calc ∑ x, π x * (w x - expect P w n x) ^ 2 ≤ ∑ x, π x * 4 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdiff x) (hπ0 x)
        _ = 4 := by rw [← Finset.sum_mul, hπ1]; ring
    have hh : 0 ≤ ∑ x, π x * h x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
    calc (∑ x, π x * h x * (w x - expect P w n x)) ^ 2
        ≤ (∑ x, π x * h x ^ 2) * ∑ x, π x * (w x - expect P w n x) ^ 2 := hcs
      _ ≤ (∑ x, π x * h x ^ 2) * 4 := mul_le_mul_of_nonneg_left hsum hh
      _ = 4 * ∑ x, π x * h x ^ 2 := by ring
  have hGb : |G| ≤ 2 * Real.sqrt (∑ x, π x * h x ^ 2) := by
    have := Real.abs_le_sqrt hG2
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
      at this
  -- residual part
  set R := ∑ x, π x * sens P ρ w n x with hRdef
  have hR2 : R ^ 2 ≤ n * ∑ x, ∑ y, π x * P x y * ρ x y ^ 2 := by
    have hcs := wcs_pointwise π (sens P ρ w n) (fisher P ρ n)
      (expect P (fun y => w y ^ 2) n) hπ0 (fisher_nonneg P ρ hP n)
      (expect_nonneg P _ hP (fun z => sq_nonneg _) n) (sens_sq_le P ρ w hP h1 hρ n)
    have hF := fisher_stat P ρ π hπ n
    have hE : ∑ x, π x * expect P (fun y => w y ^ 2) n x ≤ 1 := by
      rw [stationary_expect P π hπ _ n]
      calc ∑ x, π x * w x ^ 2 ≤ ∑ x, π x * 1 := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (by
              have := abs_le.mp (hw x); nlinarith) (hπ0 x)
        _ = 1 := by simp [hπ1]
    have hF0 : 0 ≤ ∑ x, π x * fisher P ρ n x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (fisher_nonneg P ρ hP n x)
    calc R ^ 2 ≤ (∑ x, π x * fisher P ρ n x) * ∑ x, π x * expect P (fun y => w y ^ 2) n x := hcs
      _ ≤ (∑ x, π x * fisher P ρ n x) * 1 := mul_le_mul_of_nonneg_left hE hF0
      _ = n * ∑ x, ∑ y, π x * P x y * ρ x y ^ 2 := by rw [mul_one, hF]
  have hRb : |R| ≤ Real.sqrt (n * ∑ x, ∑ y, π x * P x y * ρ x y ^ 2) := Real.abs_le_sqrt hR2
  rw [hsplit]
  calc |G + R| ≤ |G| + |R| := abs_add_le G R
    _ ≤ _ := add_le_add hGb hRb

/-! ### Parity violation as an energy (vertex) perturbation -/

/-- Probability current `(π x P x y − π y P y x)/2`. -/
noncomputable def curr (P : S → S → ℝ) (π : S → ℝ) (x y : S) : ℝ := (π x * P x y - π y * P y x) / 2

/-- Traffic `(π x P x y + π y P y x)/2`. -/
noncomputable def traf (P : S → S → ℝ) (π : S → ℝ) (x y : S) : ℝ := (π x * P x y + π y * P y x) / 2

/-- Residual score: chirality-weighted current per unit flux. -/
noncomputable def vres (P : S → S → ℝ) (π c : S → ℝ) (a : ℝ) (x y : S) : ℝ :=
  (c x - a) * curr P π x y / (π x * P x y)

lemma curr_col (P : S → S → ℝ) (π : S → ℝ) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ : ∀ y, ∑ x, π x * P x y = π y) (y : S) : ∑ x, curr P π x y = 0 := by
  simp only [curr, ← Finset.sum_div, Finset.sum_sub_distrib, hπ, ← Finset.mul_sum, h1]
  ring

lemma curr_row (P : S → S → ℝ) (π : S → ℝ) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ : ∀ y, ∑ x, π x * P x y = π y) (x : S) : ∑ y, curr P π x y = 0 := by
  simp only [curr, ← Finset.sum_div, Finset.sum_sub_distrib, hπ, ← Finset.mul_sum, h1]
  ring

omit [Fintype S] in
lemma curr_zero_of (P : S → S → ℝ) (π : S → ℝ)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0) {x y : S} (h : π x * P x y = 0) :
    curr P π x y = 0 := by
  simp [curr, h, hrev x y h]

omit [Fintype S] in
lemma flux_mul_vres (P : S → S → ℝ) (π c : S → ℝ) (a : ℝ)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0) (x y : S) :
    π x * P x y * vres P π c a x y = (c x - a) * curr P π x y := by
  by_cases h : π x * P x y = 0
  · rw [h, curr_zero_of P π hrev h]; ring
  · unfold vres; rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

lemma vres_mean (P : S → S → ℝ) (π c : S → ℝ) (a : ℝ) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0) (x : S) :
    ∑ y, P x y * vres P π c a x y = 0 := by
  by_cases hx : π x = 0
  · refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : π x * P x y = 0 := by rw [hx, zero_mul]
    simp [vres, curr_zero_of P π hrev h0]
  · have e : ∀ y, P x y * vres P π c a x y = (c x - a) * curr P π x y / π x := by
      intro y
      rw [eq_div_iff hx, ← flux_mul_vres P π c a hrev x y]
      ring
    simp only [e, ← Finset.sum_div, ← Finset.mul_sum, curr_row P π h1 hπ x, mul_zero,
      zero_div]

/-- The remainder of a vertex perturbation is Gibbs-compatible with `h = c − k`. -/
lemma vres_gibbs (P ξ : S → S → ℝ) (π c : S → ℝ) (a k : ℝ) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0)
    (hvert : ∀ y, ∑ x, π x * P x y * ξ x y = ∑ x, traf P π x y * (c y - c x)) (y : S) :
    ∑ x, π x * P x y * (ξ x y - vres P π c a x y)
      = π y * (c y - k) - ∑ x, π x * (c x - k) * P x y := by
  have hJ := curr_col P π h1 hπ y
  have e1 : ∑ x, π x * P x y * (ξ x y - vres P π c a x y)
      = ∑ x, traf P π x y * (c y - c x) - ∑ x, (c x - a) * curr P π x y := by
    rw [← hvert y, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_sub, flux_mul_vres P π c a hrev x y]
  have e2 : ∑ x, (c x - a) * curr P π x y = ∑ x, c x * curr P π x y := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hJ, mul_zero, sub_zero]
  have e3 : ∑ x, traf P π x y * (c y - c x)
      = ∑ x, π x * P x y * (c y - c x) + ∑ x, c x * curr P π x y := by
    have : ∀ x, traf P π x y * (c y - c x)
        = π x * P x y * (c y - c x) + c x * curr P π x y - c y * curr P π x y := by
      intro x; simp only [traf, curr]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hJ,
      mul_zero, sub_zero]
  have e4 : ∑ x, π x * P x y * (c y - c x) = π y * (c y - k) - ∑ x, π x * (c x - k) * P x y := by
    have : ∀ x, π x * P x y * (c y - c x)
        = π x * P x y * (c y - k) - π x * (c x - k) * P x y := by intro x; ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ]
  rw [e1, e2, e3, e4]
  ring

omit [Fintype S] in
lemma vres_fisher (P : S → S → ℝ) (π c : S → ℝ) (a : ℝ)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0) (x y : S) :
    π x * P x y * vres P π c a x y ^ 2 = (c x - a) ^ 2 * curr P π x y ^ 2 / (π x * P x y) := by
  by_cases h : π x * P x y = 0
  · rw [h, curr_zero_of P π hrev h]; simp
  · unfold vres; field_simp

/-- **Memory costs dissipation.** For parity violation acting as an energy (vertex)
perturbation along the chirality `c`, the selection slope after `n` steps from the unbiased
steady state obeys
`|slope| ≤ 2 √(Σ π (c − k)²) + √(n · Σ (c x − a)² curr² / (π x P x y))`
for all constants `a`, `k` (take `k = E_π c` for the variance). The first term is the
equilibrium listening count; the second needs probability currents, i.e. dissipation. -/
theorem memory_cost_bound (P ξ : S → S → ℝ) (π c w : S → ℝ) (a k : ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0)
    (hvert : ∀ y, ∑ x, π x * P x y * ξ x y = ∑ x, traf P π x y * (c y - c x))
    (hw : ∀ x, |w x| ≤ 1) (n : ℕ) :
    |∑ x, π x * sens P ξ w n x|
      ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2)
        + Real.sqrt (n * ∑ x, ∑ y, (c x - a) ^ 2 * curr P π x y ^ 2 / (π x * P x y)) := by
  have h := slope_split_bound P ξ (vres P π c a) π (fun x => c x - k) w hP h1 hπ0 hπ1 hπ
    (vres_mean P π c a h1 hπ hrev) (vres_gibbs P ξ π c a k h1 hπ hrev hvert) hw n
  simp only [vres_fisher P π c a hrev] at h
  exact h

/-- **No memory without dissipation.** In detailed balance (`curr = 0`), the selection slope
never exceeds the equilibrium value `2 √Var_π(c)`, however many steps the mechanism runs. -/
theorem no_memory_without_current (P ξ : S → S → ℝ) (π c w : S → ℝ) (k : ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : ∀ y, ∑ x, π x * P x y = π y)
    (hdb : ∀ x y, curr P π x y = 0)
    (hvert : ∀ y, ∑ x, π x * P x y * ξ x y = ∑ x, traf P π x y * (c y - c x))
    (hw : ∀ x, |w x| ≤ 1) (n : ℕ) :
    |∑ x, π x * sens P ξ w n x| ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2) := by
  have hrev : ∀ x y, π x * P x y = 0 → π y * P y x = 0 := by
    intro x y hxy
    have := hdb x y
    simp only [curr, hxy] at this
    linarith
  have h := memory_cost_bound P ξ π c w 0 k hP h1 hπ0 hπ1 hπ hrev hvert hw n
  simp only [hdb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Finset.sum_const_zero, Real.sqrt_zero, add_zero] at h
  exact h

/-! ### The vertex score of a lazy chain -/

/-- Parity violation as an energy perturbation along `c`: off-diagonal rates are multiplied by
`exp(ε (c y − c x)/2)` and the waiting probability compensates. This is the first-order score. -/
noncomputable def vscore [DecidableEq S] (P : S → S → ℝ) (c : S → ℝ) (x y : S) : ℝ :=
  if x = y then -(∑ z, P x z * (c z - c x)) / (2 * P x x) else (c y - c x) / 2

lemma vscore_mean [DecidableEq S] (P : S → S → ℝ) (c : S → ℝ) (hlazy : ∀ x, P x x ≠ 0)
    (x : S) : ∑ y, P x y * vscore P c x y = 0 := by
  have e : ∀ y, P x y * vscore P c x y
      = P x y * (c y - c x) / 2 - (if x = y then (∑ z, P x z * (c z - c x)) / 2 else 0) := by
    intro y
    by_cases h : x = y
    · subst h; rw [vscore, if_pos rfl, if_pos rfl]; field_simp [hlazy x]; ring
    · rw [vscore, if_neg h, if_neg h]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

lemma vscore_vertex [DecidableEq S] (P : S → S → ℝ) (π c : S → ℝ) (hlazy : ∀ x, P x x ≠ 0)
    (y : S) : ∑ x, π x * P x y * vscore P c x y = ∑ x, traf P π x y * (c y - c x) := by
  have e : ∀ x, π x * P x y * vscore P c x y
      = π x * P x y * (c y - c x) / 2
        - (if x = y then π y * (∑ z, P y z * (c z - c y)) / 2 else 0) := by
    intro x
    by_cases h : x = y
    · subst h; rw [vscore, if_pos rfl, if_pos rfl]; field_simp [hlazy x]; ring
    · rw [vscore, if_neg h, if_neg h]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : π y * (∑ z, P y z * (c z - c y)) = ∑ x, π y * P y x * (c x - c y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : ∀ x, traf P π x y * (c y - c x)
      = π x * P x y * (c y - c x) / 2 - π y * P y x * (c x - c y) / 2 := by
    intro x; simp only [traf]; ring
  rw [e2, Finset.sum_congr rfl fun x _ => e3 x, Finset.sum_sub_distrib, Finset.sum_div]

/-! ### Dissipation per edge -/

/-- `curr²(1/F_xy + 1/F_yx) = (F_xy − F_yx) sinh(A)/2` with `A = log(F_xy/F_yx)`; equivalently
`σₑ · sinh(A)/(2A)` with the edge entropy production `σₑ = (F_xy − F_yx) A`. -/
theorem edge_dissipation (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    ((f - g) / 2) ^ 2 * (1 / f + 1 / g) = (f - g) * Real.sinh (Real.log (f / g)) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hf hg)]
  field_simp
  ring

/-- `sinh x ≤ x cosh x` for `x ≥ 0` (equivalently `tanh x ≤ x`). -/
lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hmono : MonotoneOn (fun t => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro t _
      exact (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hd : HasDerivAt (fun t => t * Real.cosh t - Real.sinh t)
          (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
        ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
      rw [hd.deriv]
      have : 0 ≤ t * Real.sinh t := mul_nonneg ht0.le (Real.sinh_nonneg_iff.mpr ht0.le)
      linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h
  linarith

/-- **Residual ≤ cosh(A)/2 × edge entropy production.** With `A = log(F_xy/F_yx)`,
`curr²(1/F_xy + 1/F_yx) ≤ cosh(A)/2 · (F_xy − F_yx) A`. Near equilibrium this is `σₑ/2`. -/
theorem edge_dissipation_le (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    ((f - g) / 2) ^ 2 * (1 / f + 1 / g)
      ≤ Real.cosh (Real.log (f / g)) / 2 * ((f - g) * Real.log (f / g)) := by
  rw [edge_dissipation f g hf hg]
  set A := Real.log (f / g) with hA
  rcases le_total g f with hgf | hfg
  · have hA0 : 0 ≤ A := Real.log_nonneg ((one_le_div hg).mpr hgf)
    have := sinh_le_mul_cosh hA0
    have hfg0 : 0 ≤ f - g := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hfg0]
  · have hA0 : A ≤ 0 := Real.log_nonpos (div_nonneg hf.le hg.le) ((div_le_one hg).mpr hfg)
    have := sinh_le_mul_cosh (neg_nonneg.mpr hA0)
    rw [Real.sinh_neg, Real.cosh_neg] at this
    have hgf0 : 0 ≤ g - f := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hgf0]

end MemoryCost

end ChiralBound
