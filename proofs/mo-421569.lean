import OMAStatements.S_mo_421569

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_421569
open scoped BigOperators

private theorem sq_le_two_exp (y : ℝ) (hy : 0 ≤ y) : y ^ 2 ≤ 2 * Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy 2
  norm_num [Nat.factorial] at h
  linarith

private theorem exp_taylor_upper (u : ℝ) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 * Real.exp |u| := by
  have hExp : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
  by_cases hu : |u| ≤ 1
  · have h := (le_abs_self (Real.exp u - 1 - u)).trans
      (Real.abs_exp_sub_one_sub_id_le hu)
    nlinarith [mul_le_mul_of_nonneg_left hExp (sq_nonneg u)]
  · have habs : 1 ≤ |u| := le_of_lt (lt_of_not_ge hu)
    have hsq : |u| ≤ u ^ 2 := by
      calc
        |u| = 1 * |u| := (one_mul _).symm
        _ ≤ |u| * |u| := mul_le_mul_of_nonneg_right habs (abs_nonneg u)
        _ = u ^ 2 := by rw [← pow_two, sq_abs]
    have hsqExp : u ^ 2 ≤ u ^ 2 * Real.exp |u| := by
      simpa using mul_le_mul_of_nonneg_left hExp (sq_nonneg u)
    have hExpBound : Real.exp u ≤ u ^ 2 * Real.exp |u| := by
      refine (Real.exp_le_exp.mpr (le_abs_self u)).trans ?_
      simpa using mul_le_mul_of_nonneg_right (habs.trans hsq) (Real.exp_nonneg |u|)
    linarith [neg_le_abs u, hsq.trans hsqExp]

private theorem localMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hMeas : Measurable X) (hInt : Integrable X μ)
    (hMean : (∫ ω, X ω ∂μ) = 0) {R L t : ℝ} (hR : 0 < R) (ht : |t| ≤ R)
    (hExp : Integrable (fun ω => Real.exp (2 * R * |X ω|)) μ)
    (hBound : (∫ ω, Real.exp (2 * R * |X ω|) ∂μ) ≤ L) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ Real.exp (momentConstant R L * t ^ 2) := by
  have htX (ω : Ω) : |t * X ω| ≤ R * |X ω| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have hRprod (ω : Ω) : 0 ≤ R * |X ω| := mul_nonneg hR.le (abs_nonneg _)
  have hExpInt : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply hExp.mono' (hMeas.const_mul t).exp.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans ((htX ω).trans (by linarith [hRprod ω]))
  refine ⟨hExpInt, ?_⟩
  let C := 4 * t ^ 2 / R ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPoint (ω : Ω) :
      Real.exp (t * X ω) ≤ 1 + t * X ω + C * Real.exp (2 * R * |X ω|) := by
    have hScale : (X ω) ^ 2 ≤ (2 / R ^ 2) * Real.exp (R * |X ω|) := by
      have h := sq_le_two_exp (R * |X ω|) (hRprod ω)
      rw [mul_pow, sq_abs] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR)]
      simpa [mul_comm] using h
    have hterm₁ : 2 * (t * X ω) ^ 2 * Real.exp |t * X ω| ≤
        2 * t ^ 2 * ((X ω) ^ 2 * Real.exp (R * |X ω|)) := by
      simpa only [mul_pow, mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htX ω))
          (show 0 ≤ 2 * (t * X ω) ^ 2 by positivity)
    have hterm₂ : 2 * t ^ 2 * ((X ω) ^ 2 * Real.exp (R * |X ω|)) ≤
        C * Real.exp (2 * R * |X ω|) := by
      calc
        _ ≤ 2 * t ^ 2 * (((2 / R ^ 2) * Real.exp (R * |X ω|)) *
            Real.exp (R * |X ω|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale (Real.exp_nonneg _))
            (by positivity)
        _ = _ := by
          rw [show 2 * R * |X ω| = (R * |X ω|) + (R * |X ω|) by ring, Real.exp_add]
          dsimp [C]
          ring
    exact (exp_taylor_upper (t * X ω)).trans (add_le_add le_rfl (hterm₁.trans hterm₂))
  have hInt₁ : Integrable (fun ω => 1 + t * X ω) μ := (integrable_const _).add (hInt.const_mul _)
  have hInt₂ : Integrable (fun ω => C * Real.exp (2 * R * |X ω|)) μ := hExp.const_mul _
  calc
    mgf X μ t ≤ ∫ ω, (1 + t * X ω) + C * Real.exp (2 * R * |X ω|) ∂μ :=
      integral_mono hExpInt (hInt₁.add hInt₂) hPoint
    _ = 1 + C * (∫ ω, Real.exp (2 * R * |X ω|) ∂μ) := by
      rw [integral_add hInt₁ hInt₂, integral_add (integrable_const _) (hInt.const_mul _),
        integral_const_mul, integral_const_mul, hMean]
      simp
    _ ≤ 1 + C * L := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound hC)
    _ ≤ Real.exp (momentConstant R L * t ^ 2) := by
      have heq : C * L = momentConstant R L * t ^ 2 := by
        dsimp [C, momentConstant]
        ring
      rw [heq, add_comm]
      exact Real.add_one_le_exp _

private theorem familyMoment {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → ℝ} {a : J → I → ℝ}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    {R K : ℝ} (hMom : ∀ i t, |t| ≤ R → Integrable (fun ω => Real.exp (t * X i ω)) μ ∧
      mgf (X i) μ t ≤ Real.exp (K * t ^ 2))
    (hNormalize : ∀ j, ∑ i, (a j i) ^ 2 = 1) (j : J) (s : ℝ)
    (hSmall : ∀ i, |s| * |a j i| ≤ R) :
    Integrable (fun ω => Real.exp (s * sumFamily X a j ω)) μ ∧
      (∫ ω, Real.exp (s * sumFamily X a j ω) ∂μ) ≤ Real.exp (K * s ^ 2) := by
  classical
  let Y (i : I) (ω : Ω) := a j i * X i ω
  have hIndY : iIndepFun Y μ := hInd.comp (fun i (x : ℝ) => a j i * x)
    (fun _ => measurable_const.mul measurable_id)
  have hMeasY (i : I) : Measurable (Y i) := (hMeas i).const_mul _
  have hSmallY (i : I) : |a j i * s| ≤ R := by
    simpa [abs_mul, mul_comm] using hSmall i
  have hMomentY (i : I) : Integrable (fun ω => Real.exp (s * Y i ω)) μ := by
    convert (hMom i (a j i * s) (hSmallY i)).1 using 1
    funext ω
    congr 1
    dsimp [Y]
    ring
  have hSum (ω : Ω) : ((∑ i, Y i) : Ω → ℝ) ω = sumFamily X a j ω := by
    simp [Finset.sum_apply, Y]
  constructor
  · simpa only [hSum] using hIndY.integrable_exp_mul_sum (t := s) hMeasY
      (s := Finset.univ) (fun i _ => hMomentY i)
  · change mgf (sumFamily X a j) μ s ≤ _
    rw [show sumFamily X a j = ∑ i, Y i from funext (fun ω => (hSum ω).symm),
      hIndY.mgf_sum hMeasY]
    calc
      _ ≤ ∏ i, Real.exp (K * (a j i * s) ^ 2) := by
        refine Finset.prod_le_prod (fun _ _ => mgf_nonneg) ?_
        intro i _
        simpa [Y, mgf_const_mul] using (hMom i (a j i * s) (hSmallY i)).2
      _ = Real.exp (K * s ^ 2) := by
        rw [← Real.exp_sum]
        congr 1
        calc
          (∑ i, K * (a j i * s) ^ 2) = ∑ i, (a j i) ^ 2 * (K * s ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [← Finset.sum_mul, hNormalize j, one_mul]

private theorem logCount_pos (J : Type*) [Fintype J] [Nonempty J] : 0 < logCount J := by
  unfold logCount
  have h : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  exact Real.log_pos (by linarith)

private theorem maxEnvelope {J : Type*} [Fintype J] [Nonempty J] (z : J → ℝ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    (maxAbs z) ^ 2 ≤ 2 * b ^ 2 +
      ((4 / r ^ 2) * Real.exp (-r * b)) *
        ∑ j, (Real.exp (r * z j) + Real.exp (-r * z j)) := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : J => |z j|)
  change maxAbs z = |z j| at hj
  have hExpSum : Real.exp (r * |z j|) ≤
      ∑ j, (Real.exp (r * z j) + Real.exp (-r * z j)) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      Real.exp (r * z j) + Real.exp (-r * z j)) (fun _ _ => by positivity) (Finset.mem_univ j))
    rcases le_total 0 (z j) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hK : 0 ≤ (4 / r ^ 2) * Real.exp (-r * b) := by positivity
  have hSum : 0 ≤ ∑ j, (Real.exp (r * z j) + Real.exp (-r * z j)) := by positivity
  rw [hj]
  by_cases hz : |z j| ≤ b
  · nlinarith [sq_nonneg b, pow_le_pow_left₀ (abs_nonneg (z j)) hz 2, mul_nonneg hK hSum]
  · have hGap : 0 ≤ |z j| - b := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hz))
    have hSquare : (|z j| - b) ^ 2 ≤
        (2 / r ^ 2) * Real.exp (r * (|z j| - b)) := by
      have h := sq_le_two_exp _ (mul_nonneg hr.le hGap)
      rw [mul_pow] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr)]
      simpa [mul_comm] using h
    have hForm : Real.exp (r * (|z j| - b)) = Real.exp (-r * b) * Real.exp (r * |z j|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hOrdered := mul_le_mul_of_nonneg_left hExpSum hK
    have hSquare' : 2 * (|z j| - b) ^ 2 ≤
        ((4 / r ^ 2) * Real.exp (-r * b)) * Real.exp (r * |z j|) := by
      rw [hForm] at hSquare
      calc
        _ ≤ 2 * ((2 / r ^ 2) * (Real.exp (-r * b) * Real.exp (r * |z j|))) :=
          mul_le_mul_of_nonneg_left hSquare (by norm_num)
        _ = _ := by ring
    have hExpand : |z j| ^ 2 ≤ 2 * b ^ 2 + 2 * (|z j| - b) ^ 2 := by
      nlinarith [sq_nonneg (|z j| - 2 * b)]
    exact hExpand.trans (add_le_add le_rfl (hSquare'.trans hOrdered))

private theorem expectationBound {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [Nonempty J] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → ℝ} {a : J → I → ℝ}
    (hMeas : ∀ i, Measurable (X i)) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hExp : ∀ (j : J) (s : ℝ), s = r ∨ s = -r →
      Integrable (fun ω => Real.exp (s * sumFamily X a j ω)) μ ∧
      (∫ ω, Real.exp (s * sumFamily X a j ω) ∂μ) ≤ Real.exp (K * s ^ 2)) :
    Integrable (fun ω => (maxAbs (fun j => sumFamily X a j ω)) ^ 2) μ ∧
      (∫ ω, (maxAbs (fun j => sumFamily X a j ω)) ^ 2 ∂μ) ≤
        2 * (logCount J / r + K * r) ^ 2 + 4 / r ^ 2 := by
  classical
  let b := logCount J / r + K * r
  let A := (4 / r ^ 2) * Real.exp (-r * b)
  let S (j : J) (ω : Ω) := Real.exp (r * sumFamily X a j ω) +
    Real.exp (-r * sumFamily X a j ω)
  have hS (j) : Integrable (S j) μ := (hExp j r (Or.inl rfl)).1.add (hExp j (-r) (Or.inr rfl)).1
  have hTotal : Integrable (fun ω => ∑ j, S j ω) μ := integrable_finsetSum _ (fun j _ => hS j)
  have hEnv : Integrable (fun ω => 2 * b ^ 2 + A * ∑ j, S j ω) μ :=
    (integrable_const _).add (hTotal.const_mul _)
  have hb : 0 ≤ b := add_nonneg (div_nonneg (logCount_pos J).le hr.le) (mul_nonneg hK hr.le)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hPoint (ω : Ω) :
      (maxAbs (fun j => sumFamily X a j ω)) ^ 2 ≤ 2 * b ^ 2 + A * ∑ j, S j ω :=
    maxEnvelope (fun j => sumFamily X a j ω) hr hb
  have hMeasMax : Measurable fun ω => maxAbs (fun j => sumFamily X a j ω) := by
    unfold maxAbs
    have h := Finset.measurable_sup' (s := (Finset.univ : Finset J))
      (f := fun j ω => |sumFamily X a j ω|) Finset.univ_nonempty (fun j _ =>
        (Finset.measurable_sum _ fun i _ => (hMeas i).const_mul (a j i)).abs)
    convert h using 1
    funext ω
    rw [Finset.sup'_apply]
  have hSq : Integrable (fun ω => (maxAbs (fun j => sumFamily X a j ω)) ^ 2) μ := by
    refine hEnv.mono' (hMeasMax.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hPoint ω
  refine ⟨hSq, ?_⟩
  have hExpInt (j : J) : (∫ ω, S j ω ∂μ) ≤ 2 * Real.exp (K * r ^ 2) := by
    rw [show S j = fun ω => Real.exp (r * sumFamily X a j ω) +
      Real.exp (-r * sumFamily X a j ω) from rfl,
      integral_add (hExp j r (Or.inl rfl)).1 (hExp j (-r) (Or.inr rfl)).1, two_mul]
    exact add_le_add (hExp j r (Or.inl rfl)).2 (by simpa only [neg_sq] using (hExp j (-r) (Or.inr rfl)).2)
  have hTotalInt : (∫ ω, (∑ j, S j ω) ∂μ) ≤
      (2 * Fintype.card J : ℝ) * Real.exp (K * r ^ 2) := by
    rw [integral_finsetSum _ (fun j _ => hS j)]
    calc
      _ ≤ ∑ _j : J, 2 * Real.exp (K * r ^ 2) := Finset.sum_le_sum (fun j _ => hExpInt j)
      _ = _ := by simp; ring
  have hCard : (0 : ℝ) < 2 * Fintype.card J := by
    have hh : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    positivity
  have hCancel : A * ((2 * Fintype.card J : ℝ) * Real.exp (K * r ^ 2)) = 4 / r ^ 2 := by
    have hExpEq : Real.exp (-r * b) * Real.exp (K * r ^ 2) = Real.exp (-logCount J) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      field_simp [hr.ne']
      ring
    dsimp [A]
    calc
      _ = (4 / r ^ 2) * ((Real.exp (-r * b) * Real.exp (K * r ^ 2)) *
          (2 * Fintype.card J)) := by ring
      _ = _ := by
        rw [hExpEq, Real.exp_neg, logCount, Real.exp_log hCard, inv_mul_cancel₀ hCard.ne', mul_one]
  calc
    _ ≤ ∫ ω, 2 * b ^ 2 + A * ∑ j, S j ω ∂μ := integral_mono hSq hEnv hPoint
    _ = 2 * b ^ 2 + A * (∫ ω, (∑ j, S j ω) ∂μ) := by
      rw [integral_add (integrable_const _) (hTotal.const_mul _)]
      simp [integral_const_mul]
    _ ≤ 2 * b ^ 2 + 4 / r ^ 2 := by
      rw [← hCancel]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTotalInt hA)

theorem OMA.solution : type_of% @OMA.S_mo_421569.main := by
  intro Ω I J _ _ _ _ μ _ X a R L hInd hMeas hMean hR hL hExp hNormalize
  have hMoment (i : I) (t : ℝ) (ht : |t| ≤ R) :=
    localMoment (hMeas i) (hMean i).1 (hMean i).2 hR ht (hExp i).1 (hExp i).2
  have hK : 0 ≤ momentConstant R L := by unfold momentConstant; positivity
  have hBound (r : ℝ) (hr : 0 < r) (hSmall : ∀ j i, r * |a j i| ≤ R) :=
    expectationBound hMeas hr hK (a := a) fun j s hs =>
      familyMoment hInd hMeas hMoment hNormalize j s (fun i => by
        rcases hs with rfl | rfl
        · simpa [abs_of_pos hr] using hSmall j i
        · simpa [abs_neg, abs_of_pos hr] using hSmall j i)
  refine ⟨hBound, ?_⟩
  intro hSmall
  have hq := logCount_pos J
  have hsqrt := Real.sqrt_pos.2 hq
  have hsq := Real.sq_sqrt hq.le
  have hDivide : logCount J / Real.sqrt (logCount J) = Real.sqrt (logCount J) := by
    apply (div_eq_iff hsqrt.ne').2
    rw [← pow_two, hsq]
  refine (hBound _ hsqrt hSmall).2.trans_eq ?_
  rw [hDivide, hsq]
  rw [← one_add_mul, mul_pow, hsq]
  ring
