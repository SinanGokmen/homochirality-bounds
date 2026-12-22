import ChiralBound.FiniteBias

/-!
# `N` independent molecules, and the slope of the biased chain as a derivative

* `molecules_memory_bound`: `N` independent driven molecules with collective chirality `Σ c(x i)`: the
  constant `m` is that of one molecule.
* `biased_slope`: for driven chains with bounded rates, `∂_e E_e[w(X_t)] = Σ p₀ U^e₀`; this discharges the
  hypothesis `hG` of `finite_bias_bound`.
-/

open Finset

namespace ChiralBound

section Molecules

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- Rates of molecule `r` in the product state space. -/
def molRate (K : S → S → ℝ) (r : ι) (x y : ι → S) : ℝ :=
  if y = Function.update x r (y r) then K (x r) (y r) else 0

omit [Fintype ι] [Fintype S] [DecidableEq S] in
lemma molRate_symm_cond {r : ι} {x y : ι → S} (h : y = Function.update x r (y r)) :
    x = Function.update y r (x r) := by
  rw [h]; simp

omit [Fintype S] [DecidableEq S] in
lemma prod_update (p : S → ℝ) (r : ι) (x : ι → S) (a : S) :
    ∏ i, p (Function.update x r a i) = p a * ∏ i ∈ Finset.univ.erase r, p (x i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma sum_update (r : ι) (x : ι → S) (f : (ι → S) → ℝ)
    (hf : ∀ y, y ≠ Function.update x r (y r) → f y = 0) :
    ∑ y, f y = ∑ a, f (Function.update x r a) := by
  classical
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => Function.update x r a) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ h => by simpa using congrFun h r) (fun y _ hy => ?_) (fun _ _ _ => rfl)
  have h : y = Function.update x r (y r) := by by_contra h; exact hy (hf y h)
  exact ⟨y r, Finset.mem_univ _, by rw [← h]; exact hy, h.symm⟩

/-- **`N` independent molecules.** Each molecule has rates `K` with stationary law `p`; `m` bounds the
edge midpoints of one molecule. The number of molecules enters only through `Var` and `Σ`. -/
theorem molecules_memory_bound (K : S → S → ℝ) (p c : S → ℝ) (w : (ι → S) → ℝ)
    (H U : ℝ → (ι → S) → ℝ) (a k m t : ℝ) (ht : 0 ≤ t) (hm0 : 0 ≤ m)
    (hK : ∀ x y, 0 ≤ K x y) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hst : ∀ x, ∑ y, (p y * K y x - p x * K x y) = 0)
    (hrev : ∀ x y, p x * K x y = 0 → p y * K y x = 0)
    (hm : ∀ x y, p x * K x y ≠ 0 → |(c x + c y) / 2 - a| ≤ m)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, molRate K r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, molRate K r x y * (U s y - U s x)
        - ∑ r, ∑ y, molRate K r x y * ((∑ i, c (y i) - ∑ i, c (x i)) / 2 * (H s y - H s x))) s) :
    |∑ x : ι → S, (∏ i, p (x i)) * U 0 x|
      ≤ 2 * Real.sqrt (∑ x : ι → S, (∏ i, p (x i)) * (∑ i, c (x i) - k) ^ 2)
        + m * Real.sqrt ((chanEP fun r (x y : ι → S) => (∏ i, p (x i)) * molRate K r x y)
            * t / 2) := by
  have hsplit : ∀ (r : ι) (x : ι → S), ∏ i, p (x i) = p (x r) * ∏ i ∈ Finset.univ.erase r, p (x i) :=
    fun r x => (Finset.mul_prod_erase _ (fun i => p (x i)) (Finset.mem_univ r)).symm
  have hrest : ∀ (r : ι) (x y : ι → S), y = Function.update x r (y r) →
      ∏ i ∈ Finset.univ.erase r, p (y i) = ∏ i ∈ Finset.univ.erase r, p (x i) := fun r x y h =>
    Finset.prod_congr rfl fun i hi => by
      rw [h, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hne : ∀ (r : ι) (x y : ι → S), (∏ i, p (x i)) * molRate K r x y ≠ 0 →
      y = Function.update x r (y r) ∧ p (x r) * K (x r) (y r) ≠ 0 := by
    intro r x y h
    by_cases hu : y = Function.update x r (y r)
    · refine ⟨hu, fun h0 => h ?_⟩
      rw [molRate, ite_eq_left hu, hsplit r x]
      linear_combination (∏ i ∈ Finset.univ.erase r, p (x i)) * h0
    · exact absurd (by rw [molRate, ite_eq_right hu, mul_zero]) h
  have hcs : ∀ (r : ι) (x : ι → S), ∑ i, c (x i) = c (x r) + ∑ i ∈ Finset.univ.erase r, c (x i) :=
    fun r x => (Finset.add_sum_erase _ (fun i => c (x i)) (Finset.mem_univ r)).symm
  have hcr : ∀ (r : ι) (x y : ι → S), y = Function.update x r (y r) →
      ∑ i ∈ Finset.univ.erase r, c (y i) = ∑ i ∈ Finset.univ.erase r, c (x i) := fun r x y h =>
    Finset.sum_congr rfl fun i hi => by
      rw [h, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  refine channel_memory_bound (molRate K) (fun x => ∏ i, p (x i)) (fun x => ∑ i, c (x i)) w
    (fun r x => ∑ i ∈ Finset.univ.erase r, c (x i) + a) H U k m t ht hm0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw Ht Ut
    dH dU
  · intro r x y; unfold molRate; split_ifs; exacts [hK _ _, le_rfl]
  · exact fun x => Finset.prod_nonneg fun i _ => hp0 _
  · rw [← Fintype.prod_sum (fun (_ : ι) (s : S) => p s)]; simp [hp1]
  · intro r x
    rw [sum_update r x _ (fun y hy => by
      have h1 : molRate K r x y = 0 := ite_eq_right hy
      have h2 : molRate K r y x = 0 := ite_eq_right fun h => hy (molRate_symm_cond h)
      rw [h1, h2]; ring)]
    have e : ∀ b, (∏ i, p (Function.update x r b i)) * molRate K r (Function.update x r b) x
        - (∏ i, p (x i)) * molRate K r x (Function.update x r b)
        = (∏ i ∈ Finset.univ.erase r, p (x i)) * (p b * K b (x r) - p (x r) * K (x r) b) := by
      intro b
      have h1 : molRate K r (Function.update x r b) x = K b (x r) := by
        rw [molRate, ite_eq_left (by simp), Function.update_self]
      have h2 : molRate K r x (Function.update x r b) = K (x r) b := by
        rw [molRate, ite_eq_left (by simp), Function.update_self]
      rw [prod_update, h1, h2, hsplit r x]; ring
    simp only [e, ← Finset.mul_sum, hst, mul_zero]
  · intro r x y h
    by_cases hu : y = Function.update x r (y r)
    · have hu' := molRate_symm_cond hu
      rw [molRate, ite_eq_left hu, hsplit r x] at h
      rw [molRate, ite_eq_left hu', hsplit r y, hrest r x y hu]
      have h' : (p (x r) * K (x r) (y r)) * ∏ i ∈ Finset.univ.erase r, p (x i) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h' | h'
      · linear_combination (∏ i ∈ Finset.univ.erase r, p (x i)) * hrev _ _ h'
      · rw [h']; ring
    · rw [molRate, ite_eq_right fun h => hu (molRate_symm_cond h), mul_zero]
  · intro r x y h
    simp only [hcr r x y (hne r x y h).1]
  · intro r x y h
    obtain ⟨hu, hk⟩ := hne r x y h
    have := hm _ _ hk
    rw [hcs r x, hcs r y, hcr r x y hu]
    convert this using 2; ring

end Molecules

section Slope

variable {S R : Type*} [Fintype S] [Fintype R]

/-- Difference operator `v ↦ Σ_r Σ_y κ r x y (v y − v x)` as a continuous linear map. -/
noncomputable def diffOp (κ : R → S → S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v x => ∑ r, ∑ y, κ r x y * (v y - v x)
      map_add' := fun v v' => by
        ext x
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
      map_smul' := fun a v => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring }

lemma diffOp_apply (κ : R → S → S → ℝ) (v : S → ℝ) (x : S) :
    diffOp κ v x = ∑ r, ∑ y, κ r x y * (v y - v x) := rfl

lemma diffOp_norm_le (κ : R → S → S → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ r x y, |κ r x y| ≤ M) :
    ‖diffOp κ‖ ≤ Fintype.card R * (Fintype.card S * (2 * M)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  rw [Real.norm_eq_abs, diffOp_apply]
  calc |∑ r, ∑ y, κ r x y * (v y - v x)| ≤ ∑ _r : R, ∑ _y : S, 2 * M * ‖v‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul]
        have h1 : |v y - v x| ≤ 2 * ‖v‖ := by
          have a1 := norm_le_pi_norm v y
          have a2 := norm_le_pi_norm v x
          rw [Real.norm_eq_abs] at a1 a2
          linarith [abs_sub (v y) (v x)]
        calc |κ r x y| * |v y - v x| ≤ M * (2 * ‖v‖) :=
              mul_le_mul (h r x y) h1 (abs_nonneg _) hM
          _ = 2 * M * ‖v‖ := by ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The slope is a derivative**, at every bias `e`, for driven chains with bounded rates in which one event
changes `c` by at most 2. -/
theorem biased_slope (q : ℝ → R → S → S → ℝ) (c w p₀ : S → ℝ) (H : ℝ → ℝ → S → ℝ) (U : ℝ → S → ℝ)
    (e t K : ℝ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ biased q c e s r x y ∧ biased q c e s r x y ≤ K)
    (hc : ∀ s ∈ Set.Icc 0 t, ∀ r x y, q s r x y ≠ 0 → |c y - c x| ≤ 2)
    (Ht : ∀ d x, H d t x = w x) (Ut : ∀ x, U t x = 0)
    (dH : ∀ d, |d - e| ≤ 1 → ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H d s x)
      (-∑ r, ∑ y, biased q c d s r x y * (H d s y - H d s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, biased q c e s r x y * (U s y - U s x)
        - ∑ r, ∑ y, biased q c e s r x y * ((c y - c x) / 2 * (H e s y - H e s x))) s) :
    HasDerivAt (fun d => ∑ x, p₀ x * H d 0 x) (∑ x, p₀ x * U 0 x) e := by
  have hrev : ∀ s ∈ Set.Icc 0 t, t - s ∈ Set.Icc 0 t := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have dX : ∀ d, |d - e| ≤ 1 → ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun s => H d (t - s))
      (diffOp (biased q c d (t - s)) (H d (t - s))) s := fun d hd s hs => hasDerivAt_pi.mpr fun x => by
    have := HasDerivAt.comp_const_sub t s (dH d hd (t - s) (hrev s hs) x)
    simpa [diffOp_apply] using this
  have dV : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun s => U (t - s))
      (diffOp (biased q c e (t - s)) (U (t - s))
        + diffOp (fun r x y => biased q c e (t - s) r x y * ((c y - c x) / 2)) (H e (t - s))) s :=
    fun s hs => hasDerivAt_pi.mpr fun x => by
      have := HasDerivAt.comp_const_sub t s (dU (t - s) (hrev s hs) x)
      convert this using 1
      simp only [Pi.add_apply, diffOp_apply, neg_sub, sub_neg_eq_add]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨D1, hD1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs => (dX e (by simp) s hs).continuousAt.continuousWithinAt)
  obtain ⟨D2, hD2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs => (dV s hs).continuousAt.continuousWithinAt)
  set n : ℝ := Fintype.card R * (Fintype.card S * (2 * (3 * K))) with hn
  have hn0 : 0 ≤ n := by positivity
  have fac : ∀ d s r x y, biased q c (e + d) s r x y
      = biased q c e s r x y * Real.exp (d * ((c y - c x) / 2)) := fun d s r x y => by
    rw [biased, biased, mul_assoc, ← Real.exp_add]; congr 2; ring
  have est : ∀ d, |d| ≤ 1 → ∀ s ∈ Set.Icc 0 t, ∀ r x y,
      |biased q c (e + d) s r x y| ≤ 3 * K ∧
      |biased q c (e + d) s r x y - biased q c e s r x y| ≤ 3 * K * |d| ∧
      |biased q c (e + d) s r x y - biased q c e s r x y
        - d * (biased q c e s r x y * ((c y - c x) / 2))| ≤ 3 * K * d ^ 2 := by
    intro d hd s hs r x y
    obtain ⟨b0, bK⟩ := hq s hs r x y
    by_cases h0 : q s r x y = 0
    · have : ∀ d, biased q c d s r x y = 0 := fun d => by simp [biased, h0]
      simp only [this, sub_self, zero_mul, mul_zero, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
    set g := (c y - c x) / 2 with hg
    have hg1 : |g| ≤ 1 := by
      rw [hg, abs_div, abs_two]; linarith [hc s hs r x y h0]
    have hdg : |d * g| ≤ |d| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hg1
    have hdg1 : |d * g| ≤ 1 := hdg.trans hd
    have e1 := Real.abs_exp_sub_one_le hdg1
    have e2 := Real.abs_exp_sub_one_sub_id_le hdg1
    have e3 : (d * g) ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs (d * g), ← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hdg 2
    set B := biased q c e s r x y
    rw [fac]
    have f1 : B * Real.exp (d * g) - B = B * (Real.exp (d * g) - 1) := by ring
    have f2 : B * Real.exp (d * g) - B - d * (B * g) = B * (Real.exp (d * g) - 1 - d * g) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (mul_nonneg b0 (Real.exp_pos _).le)]
      have : Real.exp (d * g) ≤ 3 := by linarith [(abs_le.mp e1).2]
      nlinarith [Real.exp_pos (d * g)]
    · rw [f1, abs_mul, abs_of_nonneg b0]
      have : |Real.exp (d * g) - 1| ≤ 2 * |d| := by linarith
      calc B * _ ≤ K * (2 * |d|) := mul_le_mul bK this (abs_nonneg _) hK
        _ ≤ 3 * K * |d| := by nlinarith [mul_nonneg hK (abs_nonneg d)]
    · rw [f2, abs_mul, abs_of_nonneg b0]
      calc B * _ ≤ K * d ^ 2 := mul_le_mul bK (e2.trans e3) (abs_nonneg _) hK
        _ ≤ 3 * K * d ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg d)]
  have sub_op : ∀ κ κ' : R → S → S → ℝ, diffOp κ - diffOp κ' = diffOp fun r x y => κ r x y - κ' r x y :=
    fun κ κ' => by
      ext v x
      simp only [_root_.sub_apply, Pi.sub_apply, diffOp_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
  have smul_op : ∀ (d : ℝ) (κ : R → S → S → ℝ), d • diffOp κ = diffOp fun r x y => d * κ r x y :=
    fun d κ => by
      ext v x
      simp only [_root_.smul_apply, Pi.smul_apply, smul_eq_mul, diffOp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
  have key := linear_ode_param_deriv (V := S → ℝ)
    (fun d s => diffOp (biased q c (e + d) (t - s)))
    (fun s => diffOp fun r x y => biased q c e (t - s) r x y * ((c y - c x) / 2))
    (fun d s => H (e + d) (t - s)) (fun s => U (t - s)) w t (n + 1) (max D1 D2) ht (by linarith)
    (fun d hd s hs => (diffOp_norm_le _ (3 * K) (by positivity)
      (fun r x y => (est d hd _ (hrev s hs) r x y).1)).trans (by linarith))
    (fun d hd s hs => by
      simp only [add_zero]
      rw [sub_op]
      refine (diffOp_norm_le _ (3 * K * |d|) (by positivity)
        (fun r x y => (est d hd _ (hrev s hs) r x y).2.1)).trans ?_
      have : (Fintype.card R : ℝ) * (Fintype.card S * (2 * (3 * K * |d|))) = n * |d| := by
        rw [hn]; ring
      rw [this]; nlinarith [abs_nonneg d])
    (fun d hd s hs => by
      simp only [add_zero]
      rw [sub_op, smul_op, sub_op]
      refine (diffOp_norm_le _ (3 * K * d ^ 2) (by positivity)
        (fun r x y => (est d hd _ (hrev s hs) r x y).2.2)).trans ?_
      have : (Fintype.card R : ℝ) * (Fintype.card S * (2 * (3 * K * d ^ 2))) = n * d ^ 2 := by
        rw [hn]; ring
      rw [this]; nlinarith [sq_nonneg d])
    (fun d hd s hs => dX (e + d) (by simpa using hd) s hs)
    (fun d => by ext x; simp [Ht])
    (fun s hs => by simpa using dV s hs) (by ext x; simp [Ut])
    (fun s hs => ⟨by simpa using (hD1 s hs).trans (le_max_left _ _),
      (hD2 s hs).trans (le_max_right _ _)⟩)
  simp only [sub_self] at key
  have k2 : HasDerivAt (fun d => H d 0) (U 0) e := by
    have h0 : HasDerivAt (fun d => H (e + d) 0) (U 0) (e - e) := by rw [sub_self]; exact key
    have := HasDerivAt.comp_sub_const e e h0
    simpa using this
  exact HasDerivAt.fun_sum fun x _ => ((hasDerivAt_pi.mp k2) x).const_mul _

end Slope

end ChiralBound

