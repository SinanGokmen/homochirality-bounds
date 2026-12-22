import ChiralBound.DrivenMemory
import Mathlib.Analysis.ODE.Gronwall

/-!
# Beyond linear response: maximum principle, the derivative bridge, finite bias

* `backward_abs_le_one`: `|E[w(X_t) | X_s = x]| ≤ 1` for driven chains with bounded rates.
* `linear_ode_param_deriv`: for a family of linear ODEs `X' = A ε s X` the solution is differentiable
  in `ε` and the derivative solves the variation equation. So the slope `Σ p₀ U₀` is a derivative.
* `finite_bias_bound`: the dissipation bound for every finite bias `ε`, with no linearization.
-/

open Finset

namespace ChiralBound

section MaxPrinciple

variable {S R : Type*} [Fintype S] [Fintype R]

lemma hasDerivAt_posPart_sq (y : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]; norm_num
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_eq_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _), one_mul]
      rcases le_total z 0 with hz | hz
      · rw [max_eq_right hz]; nlinarith [sq_nonneg z]
      · rw [max_eq_left hz]
    · exact Asymptotics.isLittleO_pow_id one_lt_two
  · rw [max_eq_left h.le]
    have := (hasDerivAt_id' y).fun_pow 2
    refine HasDerivAt.congr_of_eventuallyEq (by simpa using this) ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

/-- Backward solutions with terminal data `≤ 0` stay `≤ 0`. -/
lemma backward_nonpos (q : ℝ → R → S → S → ℝ) (y : ℝ → S → ℝ) (t K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x z, 0 ≤ q s r x z) (hqK : ∀ s ∈ Set.Icc 0 t, ∀ r x z, q s r x z ≤ K)
    (yt : ∀ x, y t x ≤ 0)
    (dy : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => y s x)
      (-∑ r, ∑ z, q s r x z * (y s z - y s x)) s) :
    ∀ s ∈ Set.Icc 0 t, ∀ x, y s x ≤ 0 := by
  set φ : ℝ → ℝ := fun s => ∑ x, max (y s x) 0 ^ 2 with hφ
  set C : ℝ := Fintype.card R * (Fintype.card S * K) with hC
  have dφ : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ
      (∑ x, 2 * max (y s x) 0 * -∑ r, ∑ z, q s r x z * (y s z - y s x)) s := fun s hs =>
    HasDerivAt.fun_sum fun x _ => HasDerivAt.comp (h₂ := fun y : ℝ => max y 0 ^ 2) s (hasDerivAt_posPart_sq (y s x)) (dy s hs x)
  have hd : ∀ s ∈ Set.Icc 0 t, -(C * φ s)
      ≤ ∑ x, 2 * max (y s x) 0 * -∑ r, ∑ z, q s r x z * (y s z - y s x) := by
    intro s hs
    have e1 : C * φ s = ∑ x : S, ∑ _r : R, ∑ z, K * max (y s z) 0 ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC, hφ]; ring
    rw [e1, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_neg, neg_le_neg_iff, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h0 := hq s hs r x z
    have hk := hqK s hs r x z
    have a0 : 0 ≤ max (y s x) 0 := le_max_right _ _
    have b0 : 0 ≤ max (y s z) 0 := le_max_right _ _
    have p1 : max (y s x) 0 * (y s z - y s x)
        ≤ max (y s x) 0 * max (y s z) 0 - max (y s x) 0 ^ 2 := by
      rcases le_total (y s x) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]; nlinarith [le_max_left (y s z) 0]
    have p2 : 2 * (max (y s x) 0 * (y s z - y s x)) ≤ max (y s z) 0 ^ 2 := by
      nlinarith [sq_nonneg (max (y s x) 0 - max (y s z) 0), sq_nonneg (max (y s x) 0)]
    have p3 := mul_le_mul_of_nonneg_left p2 h0
    have p4 := mul_le_mul_of_nonneg_right hk (sq_nonneg (max (y s z) 0))
    linarith
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => Finset.sum_nonneg fun x _ => sq_nonneg _
  have dψ : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun s => Real.exp (C * s) * φ s)
      (Real.exp (C * s) * (C * 1) * φ s + Real.exp (C * s) *
        ∑ x, 2 * max (y s x) 0 * -∑ r, ∑ z, q s r x z * (y s z - y s x)) s := fun s hs =>
    (((hasDerivAt_id' s).const_mul C).exp).mul (dφ s hs)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs => (dψ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dψ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(dψ s (interior_subset hs)).deriv]
      have := mul_le_mul_of_nonneg_left (hd s (interior_subset hs)) (Real.exp_pos (C * s)).le
      linarith)
  intro s hs x
  have htt : t ∈ Set.Icc 0 t := ⟨hs.1.trans hs.2, le_rfl⟩
  have h := hmono hs htt hs.2
  have hz : φ t = 0 := Finset.sum_eq_zero fun x _ => by rw [max_eq_right (yt x)]; norm_num
  simp only [hz, mul_zero] at h
  have h1 : φ s ≤ 0 := by
    by_contra hc
    exact absurd h (not_le.mpr (mul_pos (Real.exp_pos _) (not_le.mp hc)))
  have h2 : max (y s x) 0 ^ 2 ≤ φ s :=
    Finset.single_le_sum (f := fun x => max (y s x) 0 ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ x)
  have h3 : max (y s x) 0 = 0 := by
    have := sq_nonneg (max (y s x) 0)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  exact h3 ▸ le_max_left _ _

/-- **Maximum principle** for the backward equation of a driven chain with bounded rates. -/
theorem backward_abs_le_one (q : ℝ → R → S → S → ℝ) (H : ℝ → S → ℝ) (t K : ℝ) (hK : 0 ≤ K)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x z, 0 ≤ q s r x z) (hqK : ∀ s ∈ Set.Icc 0 t, ∀ r x z, q s r x z ≤ K)
    (hw : ∀ x, |H t x| ≤ 1)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ z, q s r x z * (H s z - H s x)) s) :
    ∀ s ∈ Set.Icc 0 t, ∀ x, |H s x| ≤ 1 := by
  intro s hs x
  have u := backward_nonpos q (fun s x => H s x - 1) t K hK hq hqK
    (fun x => by linarith [(abs_le.mp (hw x)).2])
    (fun s hs x => by
      have := (dH s hs x).sub_const 1
      simpa using this) s hs x
  have l := backward_nonpos q (fun s x => -H s x - 1) t K hK hq hqK
    (fun x => by linarith [(abs_le.mp (hw x)).1])
    (fun s hs x => by
      have := (dH s hs x).neg.sub_const 1
      convert this using 1
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => by ring) s hs x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MaxPrinciple

section Param

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Differentiation in a parameter.** If `X ε` solves `X' = A ε s X` with `X ε 0 = v`, and `U` solves
the variation equation `U' = A 0 s U + B s X₀`, `U 0 = 0`, then `∂_ε X ε t` at `ε = 0` is `U t`. -/
theorem linear_ode_param_deriv (A : ℝ → ℝ → V →L[ℝ] V) (B : ℝ → V →L[ℝ] V) (X : ℝ → ℝ → V)
    (U : ℝ → V) (v : V) (t C D : ℝ) (ht : 0 ≤ t) (hC : 0 < C)
    (hA : ∀ ε, |ε| ≤ 1 → ∀ s ∈ Set.Icc 0 t, ‖A ε s‖ ≤ C)
    (hA1 : ∀ ε, |ε| ≤ 1 → ∀ s ∈ Set.Icc 0 t, ‖A ε s - A 0 s‖ ≤ C * |ε|)
    (hA2 : ∀ ε, |ε| ≤ 1 → ∀ s ∈ Set.Icc 0 t, ‖A ε s - A 0 s - ε • B s‖ ≤ C * ε ^ 2)
    (hX : ∀ ε, |ε| ≤ 1 → ∀ s ∈ Set.Icc 0 t, HasDerivAt (X ε) (A ε s (X ε s)) s)
    (hX0 : ∀ ε, X ε 0 = v)
    (hU : ∀ s ∈ Set.Icc 0 t, HasDerivAt U (A 0 s (U s) + B s (X 0 s)) s) (hU0 : U 0 = 0)
    (hD : ∀ s ∈ Set.Icc 0 t, ‖X 0 s‖ ≤ D ∧ ‖U s‖ ≤ D) :
    HasDerivAt (fun ε => X ε t) (U t) 0 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, ht⟩).1
  set M : ℝ := 2 * D * (Real.exp (C * t) - 1) with hM
  have key : ∀ ε, |ε| ≤ 1 → ‖X ε t - X 0 t - ε • U t‖ ≤ M * ε ^ 2 := by
    intro ε hε
    have de : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun s => X ε s - X 0 s - ε • U s)
        (A ε s (X ε s) - A 0 s (X 0 s) - ε • (A 0 s (U s) + B s (X 0 s))) s := fun s hs =>
      ((hX ε hε s hs).sub (hX 0 (by simp) s hs)).sub ((hU s hs).const_smul ε)
    have g := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s => X ε s - X 0 s - ε • U s)
      (f' := fun s => A ε s (X ε s) - A 0 s (X 0 s) - ε • (A 0 s (U s) + B s (X 0 s)))
      (δ := 0) (K := C) (ε := 2 * C * D * ε ^ 2) (a := 0) (b := t)
      (fun s hs => (de s hs).continuousAt.continuousWithinAt)
      (fun s hs => (de s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp [hX0, hU0])
      (fun s hs => by
        have hs' : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.le⟩
        have e : A ε s (X ε s) - A 0 s (X 0 s) - ε • (A 0 s (U s) + B s (X 0 s))
            = A ε s (X ε s - X 0 s - ε • U s) + (A ε s - A 0 s - ε • B s) (X 0 s)
              + ε • (A ε s - A 0 s) (U s) := by
          simp only [map_sub, map_smul, _root_.sub_apply,
            _root_.smul_apply, smul_add, smul_sub]
          abel
        have n1 : ‖A ε s (X ε s - X 0 s - ε • U s)‖ ≤ C * ‖X ε s - X 0 s - ε • U s‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hA ε hε s hs') (norm_nonneg _))
        have n2 : ‖(A ε s - A 0 s - ε • B s) (X 0 s)‖ ≤ C * ε ^ 2 * D :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hA2 ε hε s hs') (hD s hs').1 (norm_nonneg _) (by positivity))
        have n3 : ‖ε • (A ε s - A 0 s) (U s)‖ ≤ |ε| * (C * |ε| * D) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hA1 ε hε s hs') (hD s hs').2 (norm_nonneg _) (by positivity)))
            (abs_nonneg _)
        have e3 : |ε| * (C * |ε| * D) = C * ε ^ 2 * D := by
          rw [← sq_abs ε]; ring
        rw [e]
        calc _ ≤ _ := norm_add₃_le
          _ ≤ C * ‖X ε s - X 0 s - ε • U s‖ + 2 * C * D * ε ^ 2 := by rw [e3] at n3; linarith)
      t ⟨ht, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 hC.ne'] at g
    refine g.trans (le_of_eq ?_)
    rw [hM, sub_zero]; field_simp; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun e : ℝ => e ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with e he
  have he' : |e| ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at he; exact he.le
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
  exact key e he'

end Param

section Finite

variable {S R : Type*} [Fintype S] [Fintype R]

/-- The rates under the finite energy bias `ε c`. -/
noncomputable def biased (q : ℝ → R → S → S → ℝ) (c : S → ℝ) (ε s : ℝ) (r : R) (x y : S) : ℝ :=
  q s r x y * Real.exp (ε * (c y - c x) / 2)

/-- **Finite bias.** `G ε = E_ε[w(X_t)]` from an arbitrary initial law `p₀`, with slope
`Σ p₀ U^ε₀` (see `linear_ode_param_deriv`). If at every bias in `[0, ε]` the boundary, relaxation and
dissipation terms are at most `Bd` and `Sg`, then `|G ε − G 0| ≤ ε (Bd + m √(Sg/2))`. -/
theorem finite_bias_bound (q : ℝ → R → S → S → ℝ) (c w : S → ℝ) (b : R → S → ℝ)
    (p H U : ℝ → ℝ → S → ℝ) (p₀ : S → ℝ) (Sig Rel : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (k m t ε K Bd Sg : ℝ)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hm0 : 0 ≤ m) (hK : 0 ≤ K)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ q s r x y)
    (hqK : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ r x y, biased q c e s r x y ≤ K)
    (hG : ∀ e ∈ Set.Icc 0 ε, HasDerivAt G (∑ x, p₀ x * U e 0 x) e)
    (hpi : ∀ e x, p e 0 x = p₀ x)
    (hp0 : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ p e s x)
    (hp1 : ∀ e ∈ Set.Icc 0 ε, ∑ x, p e t x = 1)
    (hrev : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ r x y,
      p e s x * biased q c e s r x y = 0 → p e s y * biased q c e s r y x = 0)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ r x y, q s r x y ≠ 0 → b r x = b r y)
    (hm : ∀ s ∈ Set.Icc 0 t, ∀ r x y, q s r x y ≠ 0 →
      |(c x + c y) / 2 - (b r x + b r y) / 2| ≤ m)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ e x, H e t x = w x) (Ut : ∀ e x, U e t x = 0)
    (dp : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => p e s x)
      (∑ r, ∑ y, (p e s y * biased q c e s r y x - p e s x * biased q c e s r x y)) s)
    (dH : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H e s x)
      (-∑ r, ∑ y, biased q c e s r x y * (H e s y - H e s x)) s)
    (dU : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U e s x)
      (-∑ r, ∑ y, biased q c e s r x y * (U e s y - U e s x)
        - ∑ r, ∑ y, biased q c e s r x y * ((c y - c x) / 2 * (H e s y - H e s x))) s)
    (dSig : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (Sig e) (chanEP fun r x y => p e s x * biased q c e s r x y) s)
    (dRel : ∀ e ∈ Set.Icc 0 ε, ∀ s ∈ Set.Icc 0 t, HasDerivAt (Rel e)
      (∑ r, ∑ x, |chanRate (fun r x y => p e s x * biased q c e s r x y) r x| * |c x - b r x|) s)
    (hBd : ∀ e ∈ Set.Icc 0 ε, ∑ x, p e t x * |c x - k| + ∑ x, p₀ x * |c x - k|
      + (Rel e t - Rel e 0) ≤ Bd)
    (hSg : ∀ e ∈ Set.Icc 0 ε, Sig e t - Sig e 0 ≤ Sg) :
    |G ε - G 0| ≤ ε * (Bd + m * Real.sqrt (Sg / 2)) := by
  have hbq : ∀ e, ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ biased q c e s r x y := fun e s hs r x y =>
    mul_nonneg (hq s hs r x y) (Real.exp_pos _).le
  have ne : ∀ {e s r x y}, p e s x * biased q c e s r x y ≠ 0 → q s r x y ≠ 0 := fun h h0 =>
    h (by simp [biased, h0])
  have slope : ∀ e ∈ Set.Icc 0 ε, |∑ x, p₀ x * U e 0 x| ≤ Bd + m * Real.sqrt (Sg / 2) := by
    intro e he
    have hH := backward_abs_le_one (biased q c e) (H e) t K hK (hbq e) (hqK e he)
      (fun x => by rw [Ht]; exact hw x) (dH e he)
    have h := driven_memory_bound (biased q c e) c w b (p e) (H e) (U e) (Sig e) (Rel e) k m t ht
      hm0 (hbq e) (hp0 e he) (hp1 e he) (hrev e he)
      (fun s hs r x y h => hb s hs r x y (ne h)) (fun s hs r x y h => hm s hs r x y (ne h))
      hw (Ht e) (Ut e) hH (dp e he) (dH e he) (dU e he) (dSig e he) (dRel e he)
    simp only [hpi] at h
    have s1 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hSg e he) (by norm_num : (0:ℝ) ≤ 2))
    linarith [hBd e he, mul_le_mul_of_nonneg_left s1 hm0]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G)
    (f' := fun e => ∑ x, p₀ x * U e 0 x) (s := Set.Icc 0 ε) (C := Bd + m * Real.sqrt (Sg / 2))
    (fun e he => (hG e he).hasDerivWithinAt) (fun e he => by rw [Real.norm_eq_abs]; exact slope e he)
    (convex_Icc 0 ε) (⟨le_rfl, hε⟩ : (0:ℝ) ∈ Set.Icc 0 ε) (⟨hε, le_rfl⟩ : ε ∈ Set.Icc 0 ε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hε] at h
  linarith

end Finite

end ChiralBound

