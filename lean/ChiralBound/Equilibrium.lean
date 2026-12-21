import ChiralBound.Basic

/-!
# Equilibrium listening: the chirality-fluctuation bound

The kinetic theorems count chiral *events*. Here the decision is read from a system at
equilibrium. Parity violation lowers the free energy of every L unit by `ΔE/2` and raises every
D unit by `ΔE/2`, so the equilibrium is the Gibbs tilt

  `π_ε(x) = π(x) · exp(ε c(x)) / Z(ε)`,   `ε = ΔE/2RT`,

of the mirror-symmetric reference equilibrium `π`, where `c(x)` = (#L − #D units) is the
chirality of state `x`. We prove:

* `gexp_hasDerivAt` (fluctuation–response): `d/dε E_ε[w] |₀ = Cov_π(w, c)`.
* `eq_slope_bound`: for a mirror-antisymmetric outcome `|w| ≤ 1`,
  `slope² ≤ E_π[c²] = Var_π(c)`. The *equilibrium listening count* is the variance of the
  chirality in the unbiased equilibrium, not the number of events or the elapsed time.
* `eq_selection_bound`: at every finite `ε`, `(P_L − P_D)² ≤ Z(2ε)/Z(ε)² − 1` (the χ² distance
  between the biased and unbiased equilibria).
* `stationary_expect`, `eq_time_bound`: a chain started in its stationary distribution stays
  there, so the bound holds after any number of steps. Waiting does not help.
* `blocks_partition`, `blocks_selection_bound`, `blocks_variance`: `K` independent homochiral
  blocks of `m` units each (`m = 1`: independent molecules). `Z(ε) = cosh(mε)^K`,
  `(P_L − P_D)² ≤ (1 + tanh²(mε))^K − 1` and `Var(c) = K m²`. With `N = K m` units the listening
  count is `N · m`: cooperative aggregation multiplies it by the block size (Yamagata 1966).

The kinetic bounds (`pv_slope_bound`, `crn_slope_bound`, `cme_selection_bound`) still apply to
the dynamics that *reach* this equilibrium, so the events needed to equilibrate cannot be fewer
than the kinetic bound requires.
-/

open Finset

namespace ChiralBound

section Gibbs

variable {S : Type*} [Fintype S]

/-- Partition function of the parity-violating tilt `π · exp(ε c)`. -/
noncomputable def gZ (π c : S → ℝ) (ε : ℝ) : ℝ := ∑ x, π x * Real.exp (ε * c x)

/-- Expectation of `w` in the tilted equilibrium `π_ε = π · exp(ε c) / Z(ε)`. -/
noncomputable def gexp (π c w : S → ℝ) (ε : ℝ) : ℝ :=
  (∑ x, π x * Real.exp (ε * c x) * w x) / gZ π c ε

variable {π : S → ℝ} (c : S → ℝ)

lemma gZ_zero (h1 : ∑ x, π x = 1) : gZ π c 0 = 1 := by simp [gZ, h1]

lemma gZ_pos (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (ε : ℝ) : 0 < gZ π c ε := by
  unfold gZ
  obtain ⟨i, hi⟩ : ∃ i, 0 < π i := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ x, π x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hπ x) (Real.exp_pos _).le)
    ⟨i, mem_univ _, mul_pos hi (Real.exp_pos _)⟩

lemma gexp_zero (h1 : ∑ x, π x = 1) (w : S → ℝ) : gexp π c w 0 = ∑ x, π x * w x := by
  simp [gexp, gZ_zero c h1]

lemma hasDerivAt_exp_mul (a : ℝ) :
    HasDerivAt (fun ε : ℝ => Real.exp (ε * a)) a 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
  convert h using 1 <;> simp

/-- **Fluctuation–response.** `d/dε E_ε[w]` at `ε = 0` is the covariance `E[c w] − E[w] E[c]`. -/
theorem gexp_hasDerivAt (h1 : ∑ x, π x = 1) (w : S → ℝ) :
    HasDerivAt (gexp π c w) (∑ x, π x * c x * w x - (∑ x, π x * w x) * ∑ x, π x * c x) 0 := by
  have hN : HasDerivAt (fun ε => ∑ x, π x * Real.exp (ε * c x) * w x)
      (∑ x, π x * c x * w x) 0 := by
    have h := HasDerivAt.fun_sum (u := (univ : Finset S))
      (fun x _ => ((hasDerivAt_exp_mul (c x)).const_mul (π x)).mul_const (w x))
    convert h using 1
  have hZ : HasDerivAt (gZ π c) (∑ x, π x * c x) 0 :=
    HasDerivAt.fun_sum (u := (univ : Finset S))
      (fun x _ => (hasDerivAt_exp_mul (c x)).const_mul (π x))
  have hZ0 : gZ π c 0 ≠ 0 := by rw [gZ_zero c h1]; norm_num
  have h := hN.div hZ hZ0
  have e : gexp π c w = (fun ε => ∑ x, π x * Real.exp (ε * c x) * w x) / gZ π c := by
    funext ε; simp [gexp]
  rw [e]
  convert h using 1
  simp [gZ_zero c h1]

/-- Weighted Cauchy–Schwarz, by the discriminant. -/
lemma gibbs_wcs (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ) :
    (∑ x, π x * f x * g x) ^ 2 ≤ (∑ x, π x * f x ^ 2) * ∑ x, π x * g x ^ 2 := by
  have hq : ∀ t : ℝ, 0 ≤ (∑ x, π x * f x ^ 2) * (t * t) + 2 * (∑ x, π x * f x * g x) * t
      + ∑ x, π x * g x ^ 2 := by
    intro t
    have h0 : 0 ≤ ∑ x, π x * (t * f x + g x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (sq_nonneg _)
    have e : ∑ x, π x * (t * f x + g x) ^ 2 = (∑ x, π x * f x ^ 2) * (t * t)
        + 2 * (∑ x, π x * f x * g x) * t + ∑ x, π x * g x ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-- Sum of an odd function against a mirror-symmetric weight vanishes (Curie). -/
lemma sum_odd_zero (σ : S ≃ S) (hπσ : ∀ x, π (σ x) = π x) (f : S → ℝ)
    (hf : ∀ x, f (σ x) = -f x) : ∑ x, π x * f x = 0 := by
  have h := Equiv.sum_comp σ (fun x => π x * f x)
  simp only [hπσ, hf] at h
  have e : ∑ x, π x * -f x = -∑ x, π x * f x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  linarith

lemma sum_sq_le_one (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (w : S → ℝ)
    (hw1 : ∀ x, |w x| ≤ 1) : ∑ x, π x * w x ^ 2 ≤ 1 := by
  calc ∑ x, π x * w x ^ 2 ≤ ∑ x, π x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          ((sq_le_one_iff_abs_le_one (w x)).mpr (hw1 x)) (hπ x)
    _ = 1 := by simp [h1]

/-- **Equilibrium slope bound.** For a mirror-symmetric reference equilibrium and a
mirror-antisymmetric outcome `|w| ≤ 1`: `P_L − P_D = 0` at `ε = 0`, and its slope satisfies
`slope² ≤ E_π[c²] = Var_π(c)`. -/
theorem eq_slope_bound (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (σ : S ≃ S)
    (hπσ : ∀ x, π (σ x) = π x) (w : S → ℝ)
    (hwσ : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, |w x| ≤ 1) :
    ∃ slope, gexp π c w 0 = 0 ∧ HasDerivAt (gexp π c w) slope 0 ∧
      slope ^ 2 ≤ ∑ x, π x * c x ^ 2 := by
  have hw0 := sum_odd_zero σ hπσ w hwσ
  refine ⟨∑ x, π x * c x * w x, by rw [gexp_zero c h1]; exact hw0, ?_, ?_⟩
  · have h := gexp_hasDerivAt c h1 w
    rwa [hw0, zero_mul, sub_zero] at h
  · have hcs := gibbs_wcs hπ c w
    have hw2 := sum_sq_le_one hπ h1 w hw1
    have hc2 : 0 ≤ ∑ x, π x * c x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hw2 hc2]

lemma exp_sq_eq (ε a : ℝ) : Real.exp (ε * a) ^ 2 = Real.exp (2 * ε * a) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- **Equilibrium selection bound** at finite `ε`:
`(P_L − P_D)² ≤ χ²(π_ε ‖ π) = Z(2ε)/Z(ε)² − 1`. -/
theorem eq_selection_bound (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (σ : S ≃ S)
    (hπσ : ∀ x, π (σ x) = π x) (w : S → ℝ) (hwσ : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (ε : ℝ) :
    gexp π c w ε ^ 2 ≤ gZ π c (2 * ε) / gZ π c ε ^ 2 - 1 := by
  have hZ := gZ_pos c hπ h1 ε
  set Z := gZ π c ε with hZdef
  set L : S → ℝ := fun x => Real.exp (ε * c x) / Z with hL
  have hw0 := sum_odd_zero σ hπσ w hwσ
  have hsumL : ∑ x, π x * L x = 1 := by
    simp only [hL, mul_div_assoc', ← Finset.sum_div]
    exact div_self hZ.ne'
  have hg : gexp π c w ε = ∑ x, π x * (L x - 1) * w x := by
    have e : ∀ x, π x * (L x - 1) * w x = π x * Real.exp (ε * c x) * w x / Z - π x * w x :=
      fun x => by simp only [hL]; field_simp
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, hw0, sub_zero,
      ← Finset.sum_div]
    rfl
  have hchi : ∑ x, π x * (L x - 1) ^ 2 = gZ π c (2 * ε) / Z ^ 2 - 1 := by
    have e : ∀ x, π x * (L x - 1) ^ 2
        = π x * Real.exp (2 * ε * c x) / Z ^ 2 - 2 * (π x * L x) + π x := by
      intro x; simp only [hL]; rw [← exp_sq_eq]; field_simp; ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, hsumL, h1]
    simp only [gZ]
    ring
  rw [hg, ← hchi]
  have hcs := gibbs_wcs hπ (fun x => L x - 1) w
  have hw2 := sum_sq_le_one hπ h1 w hw1
  have hf2 : 0 ≤ ∑ x, π x * (L x - 1) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hw2 hf2]

/-- A distribution that is stationary for `P` stays stationary: the readout after `n` steps has
the same law as at the start. -/
lemma stationary_expect (P : S → S → ℝ) (μ : S → ℝ) (hμ : ∀ y, ∑ x, μ x * P x y = μ y)
    (w : S → ℝ) : ∀ n, ∑ x, μ x * expect P w n x = ∑ x, μ x * w x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hμ]
    exact ih

/-- **Waiting does not help.** If the biased dynamics `P` has the tilted equilibrium `π_ε` as its
stationary law and the system starts there, the decision after any number of steps obeys the
equilibrium bound. -/
theorem eq_time_bound (hπ : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (σ : S ≃ S)
    (hπσ : ∀ x, π (σ x) = π x) (w : S → ℝ) (hwσ : ∀ x, w (σ x) = -w x)
    (hw1 : ∀ x, |w x| ≤ 1) (ε : ℝ) (P : S → S → ℝ)
    (hstat : ∀ y, ∑ x, π x * Real.exp (ε * c x) / gZ π c ε * P x y
      = π y * Real.exp (ε * c y) / gZ π c ε) (n : ℕ) :
    (∑ x, π x * Real.exp (ε * c x) / gZ π c ε * expect P w n x) ^ 2
      ≤ gZ π c (2 * ε) / gZ π c ε ^ 2 - 1 := by
  rw [stationary_expect P (fun x => π x * Real.exp (ε * c x) / gZ π c ε) hstat w n]
  have e : ∑ x, π x * Real.exp (ε * c x) / gZ π c ε * w x = gexp π c w ε := by
    simp only [gexp, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  exact eq_selection_bound c hπ h1 σ hπσ w hwσ hw1 ε

end Gibbs

section Blocks

/-- Chirality sign of one homochiral block: `true = L ↦ 1`, `false = D ↦ -1`. -/
def bsign : Bool → ℝ
  | true => 1
  | false => -1

lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> simp [bsign]

lemma bsign_sq (b : Bool) : bsign b ^ 2 = 1 := by cases b <;> simp [bsign]

variable (K : ℕ)

/-- Uniform (racemic) reference equilibrium on `K` independent blocks. -/
noncomputable def bπ : (Fin K → Bool) → ℝ := fun _ => (1 / 2 : ℝ) ^ K

/-- Chirality `c = m · Σ_i ±1` of `K` blocks of `m` units each. -/
def bchir (m : ℝ) : (Fin K → Bool) → ℝ := fun x => m * ∑ i, bsign (x i)

/-- The mirror flips every block. -/
def bmirror : (Fin K → Bool) ≃ (Fin K → Bool) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma bπ_sum : ∑ x, bπ K x = 1 := by
  simp [bπ, Fintype.card_bool]

lemma bchir_mirror (m : ℝ) (x : Fin K → Bool) : bchir K m (bmirror K x) = -bchir K m x := by
  simp only [bchir, bmirror, Equiv.coe_fn_mk, bsign_not, Finset.sum_neg_distrib]
  ring

/-- **Partition function of independent blocks:** `Z(ε) = cosh(mε)^K`. -/
theorem blocks_partition (m ε : ℝ) : gZ (bπ K) (bchir K m) ε = Real.cosh (m * ε) ^ K := by
  have e : ∀ x : Fin K → Bool, bπ K x * Real.exp (ε * bchir K m x)
      = ∏ i, ((1 / 2 : ℝ) * Real.exp (ε * m * bsign (x i))) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    simp only [bπ, bchir, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [gZ, e]
  rw [← Fintype.prod_sum (fun _ b => (1 / 2 : ℝ) * Real.exp (ε * m * bsign b))]
  simp only [Fintype.sum_bool, bsign, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.cosh_eq]
  congr 1
  ring_nf

lemma cosh_two_div (y : ℝ) : Real.cosh (2 * y) / Real.cosh y ^ 2 = 1 + Real.tanh y ^ 2 := by
  have hc := (Real.cosh_pos y).ne'
  rw [Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- **Independent blocks, finite ε:** `(P_L − P_D)² ≤ (1 + tanh²(mε))^K − 1`. With `m = 1` this is
`N` independent molecules at equilibrium; for small `ε` the right side is `≈ K m² ε² = N m ε²`. -/
theorem blocks_selection_bound (m ε : ℝ) (w : (Fin K → Bool) → ℝ)
    (hwσ : ∀ x, w (bmirror K x) = -w x) (hw1 : ∀ x, |w x| ≤ 1) :
    gexp (bπ K) (bchir K m) w ε ^ 2 ≤ (1 + Real.tanh (m * ε) ^ 2) ^ K - 1 := by
  have h := eq_selection_bound (bchir K m) (fun _ => by simp [bπ]) (bπ_sum K) (bmirror K)
    (fun _ => rfl) w hwσ hw1 ε
  rw [blocks_partition, blocks_partition, ← pow_mul, mul_comm K 2, pow_mul, ← div_pow,
    show m * (2 * ε) = 2 * (m * ε) by ring, cosh_two_div] at h
  exact h

/-- Second moment of one pair of block signs under the racemic reference: `δᵢⱼ`. -/
lemma blocks_pair (i j : Fin K) :
    ∑ x : Fin K → Bool, bπ K x * (bsign (x i) * bsign (x j)) = if i = j then 1 else 0 := by
  have e : ∀ x : Fin K → Bool, bπ K x * (bsign (x i) * bsign (x j))
      = ∏ k, ((1 / 2 : ℝ) * ((if k = i then bsign (x k) else 1)
          * (if k = j then bsign (x k) else 1))) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [bπ]
  simp only [e]
  rw [← Fintype.prod_sum (fun k b => (1 / 2 : ℝ) * ((if k = i then bsign b else 1)
      * (if k = j then bsign b else 1)))]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · simp [hk, Fintype.sum_bool, bsign] <;> norm_num
    · simp [hk, Fintype.sum_bool] <;> norm_num
  · simp only [hij, ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij, Fintype.sum_bool, bsign]

/-- **Listening count of independent blocks:** `Var(c) = E[c²] = K m²`. With `N = K m` units this
is `N · m`: aggregation into homochiral blocks of size `m` multiplies the equilibrium listening
count by `m`. -/
theorem blocks_variance (m : ℝ) : ∑ x, bπ K x * bchir K m x ^ 2 = K * m ^ 2 := by
  have e : ∀ x : Fin K → Bool, bπ K x * bchir K m x ^ 2
      = m ^ 2 * ∑ i, ∑ j, bπ K x * (bsign (x i) * bsign (x j)) := by
    intro x
    have hsq : (∑ i, bsign (x i)) ^ 2 = ∑ i, ∑ j, bsign (x i) * bsign (x j) := by
      rw [sq, Finset.sum_mul_sum]
    have hdist : ∑ i, ∑ j, bπ K x * (bsign (x i) * bsign (x j))
        = bπ K x * ∑ i, ∑ j, bsign (x i) * bsign (x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hdist, ← hsq]
    simp only [bchir]
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum]
  have h2 : ∑ x : Fin K → Bool, ∑ i, ∑ j, bπ K x * (bsign (x i) * bsign (x j))
      = ∑ i : Fin K, ∑ j : Fin K, ∑ x : Fin K → Bool, bπ K x * (bsign (x i) * bsign (x j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h2]
  simp only [blocks_pair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- **Independent blocks, slope:** `slope² ≤ K m²`. -/
theorem blocks_slope_bound (m : ℝ) (w : (Fin K → Bool) → ℝ)
    (hwσ : ∀ x, w (bmirror K x) = -w x) (hw1 : ∀ x, |w x| ≤ 1) :
    ∃ slope, gexp (bπ K) (bchir K m) w 0 = 0 ∧ HasDerivAt (gexp (bπ K) (bchir K m) w) slope 0 ∧
      slope ^ 2 ≤ K * m ^ 2 := by
  obtain ⟨s, h0, hd, hs⟩ := eq_slope_bound (bchir K m) (fun _ => by simp [bπ]) (bπ_sum K)
    (bmirror K) (fun _ => rfl) w hwσ hw1
  exact ⟨s, h0, hd, (blocks_variance K m) ▸ hs⟩

end Blocks

end ChiralBound
