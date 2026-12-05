import OMAStatements.S_mo_396909

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory Set Real

namespace MO396909

noncomputable section

private def f (x : ℝ) : ℝ := Real.sin (x ^ (-x))

private def P (y : ℝ) : ℝ := y - y ^ 3 / 6 + y ^ 5 / 120
private def Q (y : ℝ) : ℝ := y - y ^ 3 / 18 + y ^ 5 / 600
private def T5_lo (s : ℝ) : ℝ := 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120
private def T5_hi (s : ℝ) : ℝ := T5_lo s + s ^ 6 / 600

/-! ### Elementary exponential bounds -/

private lemma exp_ge_T5 (s : ℝ) (hs : 0 ≤ s) : T5_lo s ≤ Real.exp s := by
  have h := Real.sum_le_exp_of_nonneg hs 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial, Nat.cast_mul, Nat.cast_one, pow_zero, pow_one] at h
  unfold T5_lo
  linarith

private lemma exp_le_T5 (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Real.exp s ≤ T5_hi s := by
  have habs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs1
  have h := Real.exp_bound habs (n := 6) (by norm_num)
  rw [abs_le] at h
  have h2 := h.2
  rw [abs_of_nonneg hs0] at h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial, Nat.cast_mul, Nat.cast_one, pow_zero, pow_one] at h2
  have hs6 : 0 ≤ s ^ 6 := by positivity
  unfold T5_hi T5_lo
  linarith

private lemma exp_ge_pos (t : ℝ) (k : ℕ) (ht : 0 ≤ t) (hk : 0 < k) (l : ℝ)
    (hl : l ≤ (T5_lo (t / k)) ^ k) : l ≤ Real.exp t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : 0 ≤ t / k := div_nonneg ht (le_of_lt hk')
  have h1 : T5_lo (t / k) ≤ Real.exp (t / k) := exp_ge_T5 (t / k) hdiv
  have hpos : 0 ≤ T5_lo (t / k) := by unfold T5_lo; positivity
  have h2 : (T5_lo (t / k)) ^ k ≤ (Real.exp (t / k)) ^ k := pow_le_pow_left₀ hpos h1 k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hk')] at h2
  exact le_trans hl h2

private lemma exp_le_pos (t : ℝ) (k : ℕ) (ht : 0 ≤ t) (hk : 0 < k) (h1 : t / k ≤ 1) (u : ℝ)
    (hu : (T5_hi (t / k)) ^ k ≤ u) : Real.exp t ≤ u := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : 0 ≤ t / k := div_nonneg ht (le_of_lt hk')
  have hle : Real.exp (t / k) ≤ T5_hi (t / k) := exp_le_T5 (t / k) hdiv h1
  have h2 : (Real.exp (t / k)) ^ k ≤ (T5_hi (t / k)) ^ k :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hk')] at h2
  exact le_trans h2 hu

private lemma exp_le_neg (t : ℝ) (k : ℕ) (ht : t ≤ 0) (hk : 0 < k) (u : ℝ)
    (hu : ((T5_lo (-t / k)) ^ k)⁻¹ ≤ u) : Real.exp t ≤ u := by
  have hneg : 0 ≤ -t := by linarith
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : 0 ≤ -t / k := div_nonneg hneg (le_of_lt hk')
  have hpos : 0 < (T5_lo (-t / k)) ^ k := by
    apply pow_pos; unfold T5_lo; positivity
  have hge : (T5_lo (-t / k)) ^ k ≤ Real.exp (-t) := exp_ge_pos (-t) k hneg hk _ le_rfl
  rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact le_trans (inv_anti₀ hpos hge) hu

private lemma exp_ge_neg (t : ℝ) (k : ℕ) (ht : t ≤ 0) (hk : 0 < k) (h1 : -t / k ≤ 1) (l : ℝ)
    (hl : l ≤ ((T5_hi (-t / k)) ^ k)⁻¹) : l ≤ Real.exp t := by
  have hneg : 0 ≤ -t := by linarith
  have hle : Real.exp (-t) ≤ (T5_hi (-t / k)) ^ k := exp_le_pos (-t) k hneg hk h1 _ le_rfl
  rw [show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact le_trans hl (inv_anti₀ (Real.exp_pos _) hle)

/-! ### Taylor bound on `sin` and monotonicity of `P` and `Q` -/

private lemma nonneg_of_deriv_nonneg_at_zero {g g' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt g (g' x) x) (h0 : 0 ≤ g 0) (hg' : ∀ x ≥ 0, 0 ≤ g' x) :
    ∀ x ≥ 0, 0 ≤ g x := by
  intro x hx
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hg' y (le_of_lt (by simpa using hy)))
  exact le_trans h0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_le_P (y : ℝ) (hy : 0 ≤ y) : Real.sin y ≤ P y := by
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := by
    intro x hx; linarith [Real.sin_le hx]
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_deriv_nonneg_at_zero
      (g := fun x => Real.cos x - (1 - x ^ 2 / 2))
      (g' := fun x => x - Real.sin x)
      (fun x => ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by norm_num; ring))
      (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_deriv_nonneg_at_zero
      (g := fun x => Real.sin x - (x - x ^ 3 / 6))
      (g' := fun x => Real.cos x - (1 - x ^ 2 / 2))
      (fun x => ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub
        ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by norm_num; ring))
      (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_deriv_nonneg_at_zero
      (g := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (g' := fun x => Real.sin x - (x - x ^ 3 / 6))
      (fun x => ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
        (by norm_num; ring))
      (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ P x - Real.sin x :=
    nonneg_of_deriv_nonneg_at_zero
      (g := fun x => P x - Real.sin x)
      (g' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (fun x => ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv
        (by norm_num; ring))
      (by unfold P; simp) h4
  linarith [h5 y hy]

private lemma P_mono : MonotoneOn P (Set.Icc 0 (3 / 2 : ℝ)) := by
  have hd : ∀ y, HasDerivAt P (1 - y ^ 2 / 2 + y ^ 4 / 24) y := fun y =>
    (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).congr_deriv (by norm_num; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
  · exact fun y _ => (hd y).continuousAt.continuousWithinAt
  · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have hsq : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
    nlinarith [sq_nonneg (y ^ 2 - 9 / 4), hsq]

private lemma Q_mono : Monotone Q := by
  have hd : ∀ y, HasDerivAt Q (1 - y ^ 2 / 6 + y ^ 4 / 120) y := fun y =>
    (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 18)).add
      ((hasDerivAt_pow 5 y).div_const 600)).congr_deriv (by norm_num; ring)
  apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
  intro y
  rw [(hd y).deriv]
  nlinarith [sq_nonneg (y ^ 2 - 10)]

private lemma hasDerivAt_Q_exp (u c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => Q (Real.exp (u + c * t)) / c) (P (Real.exp (u + c * x))) x := by
  have hdLin : HasDerivAt (fun t => u + c * t) c x :=
    ((hasDerivAt_const x u).add ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)
  have hdExp : HasDerivAt (fun t => Real.exp (u + c * t)) (Real.exp (u + c * x) * c) x :=
    hdLin.exp
  have hdAll :=
    ((hdExp.sub ((hdExp.pow 3).div_const 18)).add ((hdExp.pow 5).div_const 600)).div_const c
  exact hdAll.congr_deriv (by unfold P; norm_num; field_simp [hc]; ring)

/-! ### Key tangent exponential upper bound on `x ^ (-x)` -/

private lemma rpow_neg_self_le (r u x : ℝ) (hx : 0 < x) (hu : Real.exp r ≤ u) :
    x ^ (-x) ≤ Real.exp (u - (r + 1) * x) := by
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have ht : 0 < Real.exp r / x := div_pos (Real.exp_pos r) hx
  have hlog : Real.log (Real.exp r / x) ≤ Real.exp r / x - 1 :=
    Real.log_le_sub_one_of_pos ht
  rw [Real.log_div (ne_of_gt (Real.exp_pos r)) (ne_of_gt hx), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
  have hdiv : x * (Real.exp r / x - 1) = Real.exp r - x := by field_simp [ne_of_gt hx]
  rw [hdiv] at hmul
  linarith

/-! ### Continuity, integrability, and segment bound lemmas -/

private lemma continuousOn_f : ContinuousOn f (Set.Ioi 0) := by
  unfold f
  exact Real.continuous_sin.comp_continuousOn
    (continuousOn_id.rpow continuousOn_neg (fun x hx => Or.inl (ne_of_gt hx)))

private lemma integrableOn_f_Ioc (a b : ℝ) (ha : 0 ≤ a) : IntegrableOn f (Set.Ioc a b) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) :=
    (continuousOn_f.mono (fun x hx => lt_of_le_of_lt ha hx.1)).aestronglyMeasurable
      measurableSet_Ioc
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) hmeas ?_
  filter_upwards with x
  exact Real.abs_sin_le_one _

private lemma integrableOn_exp_tail (u c a : ℝ) (hc : c < 0) :
    IntegrableOn (fun x => Real.exp (u + c * x)) (Set.Ioi a) := by
  have h : (fun x => Real.exp (u + c * x)) = fun x => Real.exp u * Real.exp (c * x) := by
    ext x; rw [Real.exp_add]
  rw [h]
  exact (integrableOn_exp_mul_Ioi hc a).const_mul (Real.exp u)

private lemma integral_exp_tail (u c a : ℝ) (hc : c < 0) :
    ∫ x in Set.Ioi a, Real.exp (u + c * x) = Real.exp (u + c * a) / (-c) := by
  have h : (fun x => Real.exp (u + c * x)) = fun x => Real.exp u * Real.exp (c * x) := by
    ext x; rw [Real.exp_add]
  rw [h, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hc a]
  rw [Real.exp_add]
  ring

private lemma integrableOn_f_Ioi_of_pos (a : ℝ) (ha : 0 < a) : IntegrableOn f (Set.Ioi a) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) :=
    (continuousOn_f.mono (fun x hx => lt_trans ha hx)).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun x => Real.exp (Real.exp 1 + (-2 : ℝ) * x)) (Set.Ioi a) :=
    integrableOn_exp_tail (Real.exp 1) (-2) a (by norm_num)
  refine Integrable.mono' hint hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx0 : 0 < x := lt_trans ha hx
  have hrpow : x ^ (-x) ≤ Real.exp (Real.exp 1 + (-2 : ℝ) * x) := by
    have := rpow_neg_self_le 1 (Real.exp 1) x hx0 le_rfl
    convert this using 2; ring
  have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
  rw [Real.norm_eq_abs]
  exact le_trans (Real.abs_sin_le_abs) (by rw [abs_of_nonneg h0]; exact hrpow)

private lemma integrableOn_f_Ioi : IntegrableOn f (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 4 ∪ Set.Ioi 4 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hunion]
  exact (integrableOn_f_Ioc 0 4 le_rfl).union (integrableOn_f_Ioi_of_pos 4 (by norm_num))

private lemma seg_pos (a b r u Alo Bhi ub : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : r < -1)
    (hu : Real.exp r ≤ u)
    (hA : Alo ≤ Real.exp (u - (r + 1) * a))
    (hB : Real.exp (u - (r + 1) * b) ≤ Bhi)
    (hBmax : Bhi ≤ 3 / 2)
    (hub : (Q Bhi - Q Alo) / (-(r + 1)) ≤ ub) :
    ∫ x in Set.Ioc a b, f x ≤ ub := by
  set c := -(r + 1)
  have hc : 0 < c := by linarith
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hcont : Continuous (fun x => P (Real.exp (u + c * x))) := by
    unfold P; fun_prop
  have hA' : Alo ≤ Real.exp (u + c * a) := by
    convert hA using 2; dsimp only [c]; ring
  have hB' : Real.exp (u + c * b) ≤ Bhi := by
    convert hB using 2; dsimp only [c]; ring
  have hle : ∫ x in Set.Ioc a b, f x ≤ ∫ x in Set.Ioc a b, P (Real.exp (u + c * x)) := by
    refine setIntegral_mono_on (integrableOn_f_Ioc a b ha)
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hrp : x ^ (-x) ≤ Real.exp (u + c * x) := by
      have := rpow_neg_self_le r u x hx0 hu
      convert this using 2; dsimp only [c]; ring
    have hupper : Real.exp (u + c * x) ≤ 3 / 2 := by
      have h1 : u + c * x ≤ u + c * b := by nlinarith [hx.2]
      exact le_trans (Real.exp_le_exp.mpr h1) (le_trans hB' hBmax)
    have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
    exact le_trans (sin_le_P _ h0)
      (P_mono ⟨h0, le_trans hrp hupper⟩ ⟨le_of_lt (Real.exp_pos _), hupper⟩ hrp)
  have hint : ∫ x in Set.Ioc a b, P (Real.exp (u + c * x)) =
      (Q (Real.exp (u + c * b)) - Q (Real.exp (u + c * a))) / c := by
    rw [← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_Q_exp u c hc0 x) (hcont.intervalIntegrable a b)]
    ring
  rw [hint] at hle
  have hQA : Q Alo ≤ Q (Real.exp (u + c * a)) := Q_mono hA'
  have hQB : Q (Real.exp (u + c * b)) ≤ Q Bhi := Q_mono hB'
  have hdiv : (Q (Real.exp (u + c * b)) - Q (Real.exp (u + c * a))) / c ≤ (Q Bhi - Q Alo) / c :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)
  exact le_trans hle (le_trans hdiv hub)

private lemma seg_neg (a b r u Ahi Blo ub : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : -1 < r)
    (hu : Real.exp r ≤ u)
    (hA : Real.exp (u - (r + 1) * a) ≤ Ahi)
    (hB : Blo ≤ Real.exp (u - (r + 1) * b))
    (hAmax : Ahi ≤ 3 / 2)
    (hub : (Q Ahi - Q Blo) / (r + 1) ≤ ub) :
    ∫ x in Set.Ioc a b, f x ≤ ub := by
  set c := -(r + 1)
  have hc : c < 0 := by linarith
  have hc0 : c ≠ 0 := ne_of_lt hc
  have hpos : 0 < r + 1 := by linarith
  have hcont : Continuous (fun x => P (Real.exp (u + c * x))) := by
    unfold P; fun_prop
  have hA' : Real.exp (u + c * a) ≤ Ahi := by
    convert hA using 2; dsimp only [c]; ring
  have hB' : Blo ≤ Real.exp (u + c * b) := by
    convert hB using 2; dsimp only [c]; ring
  have hle : ∫ x in Set.Ioc a b, f x ≤ ∫ x in Set.Ioc a b, P (Real.exp (u + c * x)) := by
    refine setIntegral_mono_on (integrableOn_f_Ioc a b ha)
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hrp : x ^ (-x) ≤ Real.exp (u + c * x) := by
      have := rpow_neg_self_le r u x hx0 hu
      convert this using 2; dsimp only [c]; ring
    have hupper : Real.exp (u + c * x) ≤ 3 / 2 := by
      have h1 : u + c * x ≤ u + c * a := by nlinarith [hx.1]
      exact le_trans (Real.exp_le_exp.mpr h1) (le_trans hA' hAmax)
    have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
    exact le_trans (sin_le_P _ h0)
      (P_mono ⟨h0, le_trans hrp hupper⟩ ⟨le_of_lt (Real.exp_pos _), hupper⟩ hrp)
  have hint : ∫ x in Set.Ioc a b, P (Real.exp (u + c * x)) =
      (Q (Real.exp (u + c * a)) - Q (Real.exp (u + c * b))) / (r + 1) := by
    rw [← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_Q_exp u c hc0 x) (hcont.intervalIntegrable a b)]
    have hce : c = -(r + 1) := rfl
    rw [hce, div_neg, div_neg]; ring
  rw [hint] at hle
  have hQA : Q (Real.exp (u + c * a)) ≤ Q Ahi := Q_mono hA'
  have hQB : Q Blo ≤ Q (Real.exp (u + c * b)) := Q_mono hB'
  have hdiv : (Q (Real.exp (u + c * a)) - Q (Real.exp (u + c * b))) / (r + 1) ≤
      (Q Ahi - Q Blo) / (r + 1) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  exact le_trans hle (le_trans hdiv hub)

private lemma seg_const (a b u M ub : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : Real.exp (-1) ≤ u) (hM : Real.exp u ≤ M) (hMmax : M ≤ 3 / 2)
    (hub : (b - a) * P M ≤ ub) :
    ∫ x in Set.Ioc a b, f x ≤ ub := by
  have hle : ∫ x in Set.Ioc a b, f x ≤ ∫ _x in Set.Ioc a b, P M := by
    refine setIntegral_mono_on (integrableOn_f_Ioc a b ha)
      (integrableOn_const (hs := by simp)) measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hrp : x ^ (-x) ≤ M := by
      have h1 := rpow_neg_self_le (-1) u x hx0 hu
      have h2 : u - (-1 + 1) * x = u := by ring
      rw [h2] at h1
      exact le_trans h1 hM
    have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
    exact le_trans (sin_le_P _ h0)
      (P_mono ⟨h0, le_trans hrp hMmax⟩ ⟨le_trans h0 hrp, hMmax⟩ hrp)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at hle
  exact le_trans hle hub

private lemma seg_lin (a b r u Ahi Blo ub : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : -1 < r)
    (hu : Real.exp r ≤ u)
    (hA : Real.exp (u - (r + 1) * a) ≤ Ahi)
    (hB : Blo ≤ Real.exp (u - (r + 1) * b))
    (hub : (Ahi - Blo) / (r + 1) ≤ ub) :
    ∫ x in Set.Ioc a b, f x ≤ ub := by
  set c := -(r + 1)
  have hc0 : c ≠ 0 := by linarith
  have hpos : 0 < r + 1 := by linarith
  have hcont : Continuous (fun x => Real.exp (u + c * x)) := by fun_prop
  have hA' : Real.exp (u + c * a) ≤ Ahi := by
    convert hA using 2; dsimp only [c]; ring
  have hB' : Blo ≤ Real.exp (u + c * b) := by
    convert hB using 2; dsimp only [c]; ring
  have hle : ∫ x in Set.Ioc a b, f x ≤ ∫ x in Set.Ioc a b, Real.exp (u + c * x) := by
    refine setIntegral_mono_on (integrableOn_f_Ioc a b ha)
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hrp : x ^ (-x) ≤ Real.exp (u + c * x) := by
      have := rpow_neg_self_le r u x hx0 hu
      convert this using 2; dsimp only [c]; ring
    have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
    exact le_trans (Real.sin_le h0) hrp
  have hd : ∀ x, HasDerivAt (fun t => Real.exp (u + c * t) / c) (Real.exp (u + c * x)) x := by
    intro x
    have hdLin : HasDerivAt (fun t => u + c * t) c x :=
      ((hasDerivAt_const x u).add ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)
    exact (hdLin.exp.div_const c).congr_deriv (by field_simp [hc0])
  have hint : ∫ x in Set.Ioc a b, Real.exp (u + c * x) =
      (Real.exp (u + c * a) - Real.exp (u + c * b)) / (r + 1) := by
    rw [← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hcont.intervalIntegrable a b)]
    have hce : c = -(r + 1) := rfl
    rw [hce, div_neg, div_neg]; ring
  rw [hint] at hle
  have hdiv : (Real.exp (u + c * a) - Real.exp (u + c * b)) / (r + 1) ≤ (Ahi - Blo) / (r + 1) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  exact le_trans hle (le_trans hdiv hub)

private lemma seg_tail (a r u Ahi ub : ℝ)
    (ha : 0 < a) (hr : -1 < r)
    (hu : Real.exp r ≤ u)
    (hA : Real.exp (u - (r + 1) * a) ≤ Ahi)
    (hub : Ahi / (r + 1) ≤ ub) :
    ∫ x in Set.Ioi a, f x ≤ ub := by
  set c := -(r + 1)
  have hc : c < 0 := by linarith
  have hpos : 0 < r + 1 := by linarith
  have hA' : Real.exp (u + c * a) ≤ Ahi := by
    convert hA using 2; dsimp only [c]; ring
  have hle : ∫ x in Set.Ioi a, f x ≤ ∫ x in Set.Ioi a, Real.exp (u + c * x) := by
    refine setIntegral_mono_on (integrableOn_f_Ioi_of_pos a ha)
      (integrableOn_exp_tail u c a hc) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    have hrp : x ^ (-x) ≤ Real.exp (u + c * x) := by
      have := rpow_neg_self_le r u x hx0 hu
      convert this using 2; dsimp only [c]; ring
    have h0 : 0 ≤ x ^ (-x) := le_of_lt (Real.rpow_pos_of_pos hx0 _)
    exact le_trans (Real.sin_le h0) hrp
  rw [integral_exp_tail u c a hc] at hle
  have hnc : -c = r + 1 := by dsimp only [c]; ring
  rw [hnc] at hle
  exact le_trans hle (le_trans (div_le_div_of_nonneg_right hA' (le_of_lt hpos)) hub)

private lemma split_Ioc {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Set.Ioc a c, f x = (∫ x in Set.Ioc a b, f x) + ∫ x in Set.Ioc b c, f x := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (integrableOn_f_Ioc a b ha) (integrableOn_f_Ioc b c (le_trans ha hab))

/-! ### Certified bounds on each of the 15 segments -/

private lemma b0 : ∫ x in Set.Ioc (0 : ℝ) (3 / 50), f x ≤ 269 / 5000 :=
  seg_pos 0 (3 / 50) (-7 / 2) (151 / 5000) (5153 / 5000) (479 / 400) (269 / 5000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_pos _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b1 : ∫ x in Set.Ioc (3 / 50 : ℝ) (3 / 20), f x ≤ 8601 / 100000 :=
  seg_pos (3 / 50) (3 / 20) (-23 / 10) (1003 / 10000) (11951 / 10000) (3359 / 2500) (8601 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_pos _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b2 : ∫ x in Set.Ioc (3 / 20 : ℝ) (27 / 100), f x ≤ 11833 / 100000 :=
  seg_pos (3 / 20) (27 / 100) (-3 / 2) (279 / 1250) (6737 / 5000) (3577 / 2500) (11833 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_pos _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b3 : ∫ x in Set.Ioc (27 / 100 : ℝ) (12 / 25), f x ≤ 20887 / 100000 :=
  seg_const (27 / 100) (12 / 25) (3679 / 10000) (14447 / 10000) (20887 / 100000)
    (by norm_num) (by norm_num)
    (exp_le_neg _ 4 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold P; norm_num)

private lemma b4 : ∫ x in Set.Ioc (12 / 25 : ℝ) (7 / 10), f x ≤ 2697 / 12500 :=
  seg_neg (12 / 25) (7 / 10) (-1 / 2) (3033 / 5000) (14429 / 10000) (517 / 400) (2697 / 12500)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_neg _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_ge_pos _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b5 : ∫ x in Set.Ioc (7 / 10 : ℝ) (23 / 25), f x ≤ 20389 / 100000 :=
  seg_neg (7 / 10) (23 / 25) (-1 / 5) (2047 / 2500) (6477 / 5000) (10863 / 10000) (20389 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_neg _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_ge_pos _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b6 : ∫ x in Set.Ioc (23 / 25 : ℝ) (23 / 20), f x ≤ 1891 / 10000 :=
  seg_neg (23 / 25) (23 / 20) 0 1 (10833 / 10000) (8607 / 10000) (1891 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp)
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_ge_neg _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b7 : ∫ x in Set.Ioc (23 / 20 : ℝ) (7 / 5), f x ≤ 8383 / 50000 :=
  seg_neg (23 / 20) (7 / 5) (1 / 4) (12841 / 10000) (4289 / 5000) (251 / 400) (8383 / 50000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b8 : ∫ x in Set.Ioc (7 / 5 : ℝ) (33 / 20), f x ≤ 6297 / 50000 :=
  seg_neg (7 / 5) (33 / 20) (21 / 50) (761 / 500) (1569 / 2500) (4399 / 10000) (6297 / 50000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 1 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 1 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 2 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b9 : ∫ x in Set.Ioc (33 / 20 : ℝ) (39 / 20), f x ≤ 10299 / 100000 :=
  seg_neg (33 / 20) (39 / 20) (3 / 5) (9111 / 5000) (883 / 2000) (2731 / 10000) (10299 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 2 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 2 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 4 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b10 : ∫ x in Set.Ioc (39 / 20 : ℝ) (23 / 10), f x ≤ 7117 / 100000 :=
  seg_neg (39 / 20) (23 / 10) (3 / 4) (21171 / 10000) (1369 / 5000) (1483 / 10000) (7117 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 2 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 4 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 8 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b11 : ∫ x in Set.Ioc (23 / 10 : ℝ) (11 / 4), f x ≤ 4471 / 100000 :=
  seg_neg (23 / 10) (11 / 4) (23 / 25) (25093 / 10000) (743 / 5000) (313 / 5000) (4471 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 4 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 8 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num) (by unfold Q; norm_num)

private lemma b12 : ∫ x in Set.Ioc (11 / 4 : ℝ) (33 / 10), f x ≤ 64 / 3125 :=
  seg_lin (11 / 4) (33 / 10) (11 / 10) (15021 / 5000) (627 / 10000) (197 / 10000) (64 / 3125)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 4 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 8 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num)

private lemma b13 : ∫ x in Set.Ioc (33 / 10 : ℝ) 4, f x ≤ 87 / 12500 :=
  seg_lin (33 / 10) 4 (13 / 10) (36693 / 10000) (199 / 10000) (39 / 10000) (87 / 12500)
    (by norm_num) (by norm_num) (by norm_num)
    (exp_le_pos _ 4 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (exp_ge_neg _ 8 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (by norm_num)

private lemma b14 : ∫ x in Set.Ioi (4 : ℝ), f x ≤ 41 / 25000 :=
  seg_tail 4 (3 / 2) (44817 / 10000) (41 / 10000) (41 / 25000)
    (by norm_num) (by norm_num)
    (exp_le_pos _ 8 (by norm_num) (by norm_num) (by norm_num) _ (by unfold T5_hi T5_lo; norm_num))
    (exp_le_neg _ 8 (by norm_num) (by norm_num) _ (by unfold T5_lo; norm_num))
    (by norm_num)

private lemma integral_lt_1618 : ∫ x in Set.Ioi (0 : ℝ), f x < 1618 / 1000 := by
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), f x =
      (∫ x in Set.Ioc (0 : ℝ) 4, f x) + ∫ x in Set.Ioi (4 : ℝ), f x := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 4 ∪ Set.Ioi 4 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hunion]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_f_Ioc 0 4 le_rfl) (integrableOn_f_Ioi_of_pos 4 (by norm_num))
  rw [hsplit,
    split_Ioc (b := 33 / 10) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 11 / 4) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 23 / 10) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 39 / 20) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 33 / 20) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 7 / 5) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 23 / 20) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 23 / 25) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 7 / 10) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 12 / 25) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 27 / 100) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 3 / 20) (by norm_num) (by norm_num) (by norm_num),
    split_Ioc (b := 3 / 50) (by norm_num) (by norm_num) (by norm_num)]
  linarith [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]

end

end MO396909

theorem OMA.solution : type_of% @OMA.S_mo_396909.main := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.sin (x ^ (-x)) < 1618 / 1000 :=
    MO396909.integral_lt_1618
  have h2 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith
