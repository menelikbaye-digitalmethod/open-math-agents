import OMAStatements.S_mo_106881

open MeasureTheory OMA.S_mo_106881

theorem OMA.solution : type_of% @OMA.S_mo_106881.main := by
  intro Ω hBounded hpos
  dsimp only
  let μ := (volume : Measure Space).restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  change 0 < μ.real Set.univ at hpos
  have hscale (u : Space → Space) :
      μ.real Set.univ • OMA.S_mo_106881.average μ u = ∫ x, u x ∂μ := by
    rw [OMA.S_mo_106881.average, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  constructor
  · intro u w hu hu2 _hw2
    let c := OMA.S_mo_106881.average μ u
    have hexpand (x : Space) :
        ‖u x - c‖ ^ 2 = ‖u x‖ ^ 2 - 2 * inner ℝ c (u x) + ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hInner : Integrable (fun x => inner ℝ c (u x)) μ := hu.const_inner c
    have he := (hInner.const_mul (2 : ℝ))
    have hVariance :
        (∫ x, ‖u x - c‖ ^ 2 ∂μ) =
          (∫ x, ‖u x‖ ^ 2 ∂μ) - μ.real Set.univ * ‖c‖ ^ 2 := by
      simp_rw [hexpand]
      have hAdd :
          (∫ x, ‖u x‖ ^ 2 - 2 * inner ℝ c (u x) + ‖c‖ ^ 2 ∂μ) =
            (∫ x, ‖u x‖ ^ 2 - 2 * inner ℝ c (u x) ∂μ) + ∫ _ : Space, ‖c‖ ^ 2 ∂μ :=
        integral_add (hu2.sub he) (integrable_const _)
      have hSub : (∫ x, ‖u x‖ ^ 2 - 2 * inner ℝ c (u x) ∂μ) =
          (∫ x, ‖u x‖ ^ 2 ∂μ) - ∫ x, 2 * inner ℝ c (u x) ∂μ := integral_sub hu2 he
      have hmean : (∫ x, u x ∂μ) = μ.real Set.univ • c := (hscale u).symm
      rw [hAdd, hSub, integral_const_mul, integral_inner hu, hmean, integral_const,
        real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    change (∫ x, ‖u x - c‖ ^ 2 ∂μ) ≤
      (∫ x, ‖u x‖ ^ 2 ∂μ) + ∫ x, ‖w x‖ ^ 2 ∂μ
    rw [hVariance]
    have hcurl : 0 ≤ ∫ x, ‖w x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    linarith [mul_nonneg hpos.le (sq_nonneg ‖c‖)]
  · let c := OMA.S_mo_106881.average μ (id : Space → Space)
    let u : Space → Space := fun x => x - c
    have hcomp : IsCompact (closure Ω) := hBounded.isCompact_closure
    have hid : Integrable (id : Space → Space) μ :=
      (continuous_id.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
    have hu : ContDiff ℝ ⊤ u := contDiff_id.sub contDiff_const
    have hui : Integrable u μ :=
      (hu.continuous.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
    have hu2 : Integrable (fun x => ‖u x‖ ^ 2) μ :=
      ((hu.continuous.norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set subset_closure
    refine ⟨u, hu, hui, hu2, ?_, ?_, ?_⟩
    · have hzero : (∫ x, u x ∂μ) = 0 := by
        change (∫ x, id x - c ∂μ) = 0
        rw [integral_sub hid (integrable_const _), integral_const, hscale, sub_self]
      change OMA.S_mo_106881.average μ u = 0
      rw [OMA.S_mo_106881.average, hzero, smul_zero]
    · intro x
      have hd : fderiv ℝ u x = ContinuousLinearMap.id ℝ Space := by
        change fderiv ℝ (fun y => id y - c) x = _
        rw [fderiv_sub_const, fderiv_id]
      ext i
      fin_cases i <;> simp [curl, coordinateDerivative, hd]
    · have hsupport : Function.support (fun x => ‖u x‖ ^ 2) = {c}ᶜ := by
        ext x
        simp [Function.support, u, sub_eq_zero]
      have hnull : μ ({c} : Set Space) = 0 := by
        change (volume : Measure Space).restrict Ω {c} = 0
        rw [Measure.restrict_apply (measurableSet_singleton c)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton c)
      apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hu2).mpr
      rw [hsupport, measure_compl (measurableSet_singleton c) (by simp [hnull]),
        hnull, tsub_zero]
      exact ENNReal.toReal_pos_iff.mp hpos |>.1
