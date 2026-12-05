import OMAStatements.S_mo_350074

open MeasureTheory Set Real
open scoped Topology

private noncomputable def gFun (t : ℝ) : ℝ :=
  t / ((|t| + 2) ^ 2 * (Real.log (|t| + 2)) ^ 2)

private lemma gFun_continuous : Continuous gFun := by
  refine continuous_id.div ?_ (fun t => ?_)
  · exact ((continuous_abs.add continuous_const).pow 2).mul
      ((Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const)
        (fun t => by
          change |t| + 2 ∈ ({0} : Set ℝ)ᶜ
          simp only [mem_compl_iff, mem_singleton_iff]
          linarith [abs_nonneg t])).pow 2)
  · have h2 : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
    have hlog : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith)
    positivity

private lemma gFun_odd (t : ℝ) : gFun (-t) = -gFun t := by
  simp only [gFun, abs_neg, neg_div]

private lemma gFun_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gFun t := by
  unfold gFun
  have hlog : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  positivity

private lemma gFun_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    gFun t ≤ 1 / ((t + 2) * (Real.log (t + 2)) ^ 2) := by
  unfold gFun
  rw [abs_of_nonneg ht]
  have hpos1 : 0 < t + 2 := by linarith
  have hlog : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
  have h1 : t ≤ t + 2 := by linarith
  calc
    t / ((t + 2) ^ 2 * Real.log (t + 2) ^ 2)
      ≤ (t + 2) / ((t + 2) ^ 2 * Real.log (t + 2) ^ 2) := by
        gcongr
    _ = 1 / ((t + 2) * Real.log (t + 2) ^ 2) := by
        field_simp

private lemma gFun_integrableOn_Ioi : IntegrableOn gFun (Ioi 0) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.log 2)⁻¹ 0
    (fun b => gFun_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    Filter.tendsto_id ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with b hb
  dsimp only [id_eq]
  have hderiv : ∀ t ∈ uIcc 0 b,
      HasDerivAt (fun x => -(Real.log (x + 2))⁻¹)
        (1 / ((t + 2) * (Real.log (t + 2)) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le hb ▸ ht).1
    have ht2 : t + 2 ≠ 0 := by linarith
    have hlog_ne : Real.log (t + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : HasDerivAt (fun x => Real.log (x + 2)) (1 / (t + 2)) t := by
      have hcomp := (Real.hasDerivAt_log ht2).comp t ((hasDerivAt_id t).add_const 2)
      change HasDerivAt (fun x => Real.log (x + 2)) ((t + 2)⁻¹ * 1) t at hcomp
      simpa [one_div] using hcomp
    have h2 := (h1.inv hlog_ne).neg
    change HasDerivAt (fun x => -(Real.log (x + 2))⁻¹)
      (-(-(1 / (t + 2)) / Real.log (t + 2) ^ 2)) t at h2
    exact h2.congr_deriv (by rw [neg_div, neg_neg, div_div])
  have hint_ub : IntervalIntegrable (fun t => 1 / ((t + 2) * (Real.log (t + 2)) ^ 2))
      volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le hb ▸ ht).1
    have hlog_ne : Real.log (t + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hg_cont : ContinuousAt (fun x : ℝ => (x + 2) * Real.log (x + 2) ^ 2) t :=
      (continuousAt_id.add continuousAt_const).mul
        ((((continuousAt_id : ContinuousAt id t).add continuousAt_const).log
          (by simp only [Pi.add_apply, id_eq]; linarith)).pow 2)
    exact (continuousAt_const.div hg_cont (mul_ne_zero (by linarith) (pow_ne_zero 2 hlog_ne)))
      |>.continuousWithinAt
  have hbound : ∫ t in (0 : ℝ)..b, ‖gFun t‖ ≤
      ∫ t in (0 : ℝ)..b, 1 / ((t + 2) * (Real.log (t + 2)) ^ 2) := by
    refine intervalIntegral.integral_mono_on hb
      (gFun_continuous.norm.intervalIntegrable 0 b) hint_ub fun t ht => ?_
    rw [Real.norm_of_nonneg (gFun_nonneg_of_nonneg ht.1)]
    exact gFun_le_of_nonneg ht.1
  have heval : ∫ t in (0 : ℝ)..b, 1 / ((t + 2) * (Real.log (t + 2)) ^ 2) =
      -(Real.log (b + 2))⁻¹ - -(Real.log (0 + 2))⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ub
  have hlogb : 0 ≤ (Real.log (b + 2))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by linarith))
  rw [heval, zero_add] at hbound
  change ∫ t in (0 : ℝ)..b, ‖gFun t‖ ≤ -(Real.log (b + 2))⁻¹ - -(Real.log 2)⁻¹ at hbound
  linarith

private lemma gFun_integrable : Integrable gFun volume := by
  have hIio : IntegrableOn gFun (Iio 0) volume := by
    have h1 : IntegrableOn (fun t => gFun (-t)) (Neg.neg ⁻¹' Ioi (0 : ℝ)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr gFun_integrableOn_Ioi
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by
      ext t; simp
    rw [hpre] at h1
    have h2 : (fun t => -gFun (-t)) = gFun := funext fun t => by rw [gFun_odd, neg_neg]
    rw [← h2]
    exact h1.neg
  have hunion : IntegrableOn gFun (Iio 0 ∪ Ioi 0) volume := hIio.union gFun_integrableOn_Ioi
  have hzero : IntegrableOn gFun {0} volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    exact integrable_zero_measure
  have huniv : Iio (0 : ℝ) ∪ Ioi 0 ∪ {0} = univ := by
    ext t
    simp only [mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, mem_univ, iff_true]
    rcases lt_trichotomy t 0 with h | rfl | h <;> simp [*]
  rw [← integrableOn_univ, ← huniv]
  exact hunion.union hzero

private noncomputable def etaFun (M t : ℝ) : ℝ :=
  t * Real.smoothTransition t * Real.smoothTransition (2 - t / M)

private lemma etaFun_contDiff (M : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (etaFun M) := by
  refine (contDiff_id.mul Real.smoothTransition.contDiff).mul ?_
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const M))

private lemma etaFun_compactSupport {M : ℝ} (hM : 1 ≤ M) : HasCompactSupport (etaFun M) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 2 * M)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  apply ht
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  unfold etaFun
  rcases hnot with ht0 | htM
  · rw [Real.smoothTransition.zero_of_nonpos ht0.le, mul_zero, zero_mul]
  · have hle : 2 - t / M ≤ 0 := by
      have : 2 < t / M := (lt_div_iff₀ (by linarith)).2 htM
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma etaFun_nonneg (M t : ℝ) : 0 ≤ etaFun M t := by
  unfold etaFun
  by_cases ht : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero, zero_mul]
  · push Not at ht
    exact mul_nonneg (mul_nonneg ht.le (Real.smoothTransition.nonneg t))
      (Real.smoothTransition.nonneg (2 - t / M))

private lemma etaFun_eq_self {M t : ℝ} (hM : 1 ≤ M) (ht1 : 1 ≤ t) (htM : t ≤ M) :
    etaFun M t = t := by
  unfold etaFun
  rw [Real.smoothTransition.one_of_one_le ht1]
  have h2 : 1 ≤ 2 - t / M := by
    have : t / M ≤ 1 := (div_le_one (by linarith)).2 htM
    linarith
  rw [Real.smoothTransition.one_of_one_le h2, mul_one, mul_one]

private lemma smoothTransition_deriv_bound :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ (∀ u, |deriv Real.smoothTransition u| ≤ C0) ∧
      (∀ u, u ∉ Icc 0 1 → deriv Real.smoothTransition u = 0) := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by decide)
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hout : ∀ u : ℝ, u ∉ Icc 0 1 → deriv Real.smoothTransition u = 0 := by
    intro u hu
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu0 | hu1
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hu0] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hu1] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [hev.deriv_eq, deriv_const]
  refine ⟨max C0 0, le_max_right _ _, fun u => ?_, hout⟩
  by_cases hu : u ∈ Icc 0 1
  · exact (hC0 u hu).trans (le_max_left _ _)
  · rw [hout u hu, abs_zero]
    exact le_max_right _ _

private lemma etaFun_hasDerivAt (M t : ℝ) :
    HasDerivAt (etaFun M)
      ((1 * Real.smoothTransition t + t * deriv Real.smoothTransition t) *
          Real.smoothTransition (2 - t / M) +
        (t * Real.smoothTransition t) *
          (deriv Real.smoothTransition (2 - t / M) * (-(1 / M)))) t := by
  have hs1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) t).hasDerivAt
  have hs2 : HasDerivAt (fun x => Real.smoothTransition (2 - x / M))
      (deriv Real.smoothTransition (2 - t / M) * (-(1 / M))) t := by
    have hlin : HasDerivAt (fun x => 2 - x / M) (-(1 / M)) t := by
      have h0 := (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).div_const M)
      change HasDerivAt (fun x => 2 - x / M) (0 - 1 / M) t at h0
      simpa using h0
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by decide) (2 - t / M)).hasDerivAt).comp t hlin
  exact ((hasDerivAt_id t).mul hs1).mul hs2

private lemma etaFun_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ t : ℝ, |deriv (etaFun M) t| ≤ C := by
  obtain ⟨C0, hC0_nonneg, hC0_le, hC0_out⟩ := smoothTransition_deriv_bound
  refine ⟨1 + 3 * C0, by linarith, fun M hM t => ?_⟩
  rw [(etaFun_hasDerivAt M t).deriv]
  have hs_le : ∀ u, |Real.smoothTransition u| ≤ 1 := fun u => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  have hterm1 : |Real.smoothTransition t * Real.smoothTransition (2 - t / M)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hs_le t) (abs_nonneg _) (hs_le _)
  have hterm2 : |t * deriv Real.smoothTransition t * Real.smoothTransition (2 - t / M)| ≤ C0 := by
    by_cases ht : t ∈ Icc 0 1
    · calc
        |t * deriv Real.smoothTransition t * Real.smoothTransition (2 - t / M)|
          = |t| * |deriv Real.smoothTransition t| * |Real.smoothTransition (2 - t / M)| := by
            simp [abs_mul]
        _ ≤ 1 * C0 * 1 := by
            gcongr
            · rw [abs_of_nonneg ht.1]; exact ht.2
            · exact hC0_le t
            · exact hs_le _
        _ = C0 := by ring
    · rw [hC0_out t ht, mul_zero, zero_mul, abs_zero]
      exact hC0_nonneg
  have hterm3 :
      |t * Real.smoothTransition t * (deriv Real.smoothTransition (2 - t / M) * (-(1 / M)))| ≤
        2 * C0 := by
    by_cases hu : 2 - t / M ∈ Icc 0 1
    · have hdiv : |t / M| ≤ 2 := by
        have h1 : 1 ≤ t / M := by linarith [hu.2]
        have h2 : t / M ≤ 2 := by linarith [hu.1]
        rw [abs_of_nonneg (by linarith)]
        exact h2
      calc
        |t * Real.smoothTransition t * (deriv Real.smoothTransition (2 - t / M) * (-(1 / M)))|
          = |t / M| * |Real.smoothTransition t| * |deriv Real.smoothTransition (2 - t / M)| := by
            simp only [abs_mul, abs_neg, abs_div, abs_one]
            ring
        _ ≤ 2 * 1 * C0 := by
            gcongr
            · exact hs_le t
            · exact hC0_le _
        _ = 2 * C0 := by ring
    · rw [hC0_out _ hu, zero_mul, mul_zero, abs_zero]
      linarith
  have hsplit :
      (1 * Real.smoothTransition t + t * deriv Real.smoothTransition t) *
          Real.smoothTransition (2 - t / M) +
        t * Real.smoothTransition t * (deriv Real.smoothTransition (2 - t / M) * (-(1 / M))) =
      Real.smoothTransition t * Real.smoothTransition (2 - t / M) +
        t * deriv Real.smoothTransition t * Real.smoothTransition (2 - t / M) +
        t * Real.smoothTransition t * (deriv Real.smoothTransition (2 - t / M) * (-(1 / M))) := by
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (Real.smoothTransition t * Real.smoothTransition (2 - t / M) +
      t * deriv Real.smoothTransition t * Real.smoothTransition (2 - t / M))
    (t * Real.smoothTransition t * (deriv Real.smoothTransition (2 - t / M) * (-(1 / M))))
  have htri2 := abs_add_le
    (Real.smoothTransition t * Real.smoothTransition (2 - t / M))
    (t * deriv Real.smoothTransition t * Real.smoothTransition (2 - t / M))
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350074.main) := by
  intro hall
  let f : (Fin 1 → ℝ) → ℝ := fun x => gFun (x 0)
  have mp := volume_preserving_funUnique (Fin 1) ℝ
  have hf_int : Integrable f volume := by
    change Integrable (gFun ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) volume
    exact (mp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      gFun_integrable
  have hf_zero : ∫ x, f x = 0 := by
    change ∫ x, gFun (MeasurableEquiv.funUnique (Fin 1) ℝ x) = 0
    have hmp : ∫ x, gFun (MeasurableEquiv.funUnique (Fin 1) ℝ x) = ∫ t, gFun t :=
      mp.integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) ℝ) gFun
    rw [hmp]
    have h1 : ∫ t, gFun (-t) = ∫ t, gFun t :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding gFun
    have h2 : ∫ t, gFun (-t) = -∫ t, gFun t := by
      simp_rw [gFun_odd, integral_neg]
    linarith
  obtain ⟨X, dX, hX, hdX, hweak, hdiv⟩ := hall 1 f hf_int hf_zero
  obtain ⟨C, hC_nonneg, hC⟩ := etaFun_deriv_bound
  let B : ℝ := C * ∫ x : Fin 1 → ℝ, ‖X x 0‖
  have hB_nonneg : 0 ≤ B := mul_nonneg hC_nonneg (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨k, hk⟩ := exists_nat_gt (100 * B + 100)
  have hk3 : (3 : ℕ) ≤ k := by
    have : (3 : ℝ) < k := by linarith
    exact_mod_cast this.le
  let M : ℝ := Real.exp k
  have hM4 : 4 ≤ M := by
    have h2k : (1 : ℝ) + k + (k : ℝ) ^ 2 / 2 ≤ M :=
      Real.quadratic_le_exp_of_nonneg (Nat.cast_nonneg k)
    nlinarith [show (3 : ℝ) ≤ k from by exact_mod_cast hk3]
  have hM1 : 1 ≤ M := by linarith
  let ψ : (Fin 1 → ℝ) → ℝ := fun x => etaFun M (x 0)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (etaFun_contDiff M).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
  have hψ_supp : HasCompactSupport ψ := by
    change HasCompactSupport (etaFun M ∘ Homeomorph.funUnique (Fin 1) ℝ)
    exact (etaFun_compactSupport hM1).comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hfderiv : ∀ x : Fin 1 → ℝ,
      fderiv ℝ ψ x (Pi.single 0 1) = deriv (etaFun M) (x 0) := by
    intro x
    let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
    have hd := (etaFun_hasDerivAt M (x 0)).hasFDerivAt.comp x L.hasFDerivAt
    change HasFDerivAt ψ _ x at hd
    rw [hd.fderiv]
    simp [L, (etaFun_hasDerivAt M (x 0)).deriv]
  have hLHS_eq : ∫ x, f x * ψ x = -∫ x, X x 0 * deriv (etaFun M) (x 0) := by
    have hdiv0 : ∀ᵐ x, dX 0 0 x = f x := by
      filter_upwards [hdiv] with x hx
      simpa using hx
    have hcongr : ∫ x, f x * ψ x = ∫ x, dX 0 0 x * ψ x :=
      integral_congr_ae (hdiv0.mono fun x hx => by dsimp only; rw [hx])
    rw [hcongr, hweak 0 0 ψ hψ_smooth hψ_supp]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hfderiv x]
  have hRHS_ub : |∫ x, f x * ψ x| ≤ B := by
    rw [hLHS_eq, abs_neg]
    have hint_prod : Integrable (fun x => X x 0 * deriv (etaFun M) (x 0)) volume := by
      have h1 : Integrable (fun x => deriv (etaFun M) (x 0) * X x 0) volume := by
        refine (hX 0).bdd_mul (c := C) ?_ (Filter.Eventually.of_forall fun x => ?_)
        · exact ((etaFun_contDiff M).continuous_deriv (by simp)).comp
            (continuous_apply 0) |>.aestronglyMeasurable
        · simpa only [Real.norm_eq_abs] using hC M hM1 (x 0)
      simpa only [mul_comm] using h1
    calc
      |∫ x, X x 0 * deriv (etaFun M) (x 0)|
        = ‖∫ x, X x 0 * deriv (etaFun M) (x 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖X x 0 * deriv (etaFun M) (x 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * ‖X x 0‖ := by
          refine integral_mono hint_prod.norm ((hX 0).norm.const_mul C) fun x => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC M hM1 (x 0)) (abs_nonneg _)
      _ = B := integral_const_mul C _
  have hLHS_1d : ∫ x, f x * ψ x = ∫ t, gFun t * etaFun M t := by
    change ∫ x, (fun t => gFun t * etaFun M t) (MeasurableEquiv.funUnique (Fin 1) ℝ x) =
      ∫ t, gFun t * etaFun M t
    exact mp.integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) ℝ)
      (fun t => gFun t * etaFun M t)
  have hint_prod_1d : Integrable (fun t => gFun t * etaFun M t) volume := by
    have hbd : ∀ t : ℝ, ‖etaFun M t‖ ≤ 2 * M := by
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (etaFun_nonneg M t)]
      by_cases ht0 : t ≤ 0
      · unfold etaFun
        rw [Real.smoothTransition.zero_of_nonpos ht0, mul_zero, zero_mul]
        linarith
      · by_cases htM : 2 * M < t
        · unfold etaFun
          have hle : 2 - t / M ≤ 0 := by
            have : 2 < t / M := (lt_div_iff₀ (by linarith)).2 htM
            linarith
          rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]
          linarith
        · push Not at ht0 htM
          unfold etaFun
          have h1 : t * Real.smoothTransition t ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) ht0.le
          have h2 : t * Real.smoothTransition t * Real.smoothTransition (2 - t / M) ≤
              t * 1 * 1 :=
            mul_le_mul h1 (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _) (by positivity)
          linarith
    have h1 : Integrable (fun t => etaFun M t * gFun t) volume :=
      gFun_integrable.bdd_mul ((etaFun_contDiff M).continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbd)
    simpa only [mul_comm] using h1
  have hnonneg_1d : ∀ t : ℝ, 0 ≤ gFun t * etaFun M t := by
    intro t
    by_cases ht : t ≤ 0
    · unfold etaFun
      rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero, zero_mul, mul_zero]
    · exact mul_nonneg (gFun_nonneg_of_nonneg (le_of_not_ge ht)) (etaFun_nonneg M t)
  have hLHS_lb : M / (8 * (Real.log (M + 2)) ^ 2) ≤ ∫ t, gFun t * etaFun M t := by
    have hset : ∫ t in Ioc (M / 2) M, gFun t * etaFun M t ≤ ∫ t, gFun t * etaFun M t :=
      setIntegral_le_integral hint_prod_1d (Filter.Eventually.of_forall hnonneg_1d)
    have hconst : M / (8 * (Real.log (M + 2)) ^ 2) =
        ∫ _ in Ioc (M / 2) M, (1 / (4 * (Real.log (M + 2)) ^ 2) : ℝ) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [hconst]
    refine le_trans (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint_prod_1d.integrableOn measurableSet_Ioc fun t ht => ?_) hset
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have ht1 : 1 ≤ t := by linarith
    have htM : t ≤ M := ht.2
    rw [etaFun_eq_self hM1 ht1 htM]
    unfold gFun
    rw [abs_of_nonneg (by linarith)]
    have hlogt : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
    have hlogM : Real.log (t + 2) ≤ Real.log (M + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hfrac : (1 / 4 : ℝ) ≤ (t / (t + 2)) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ t / (t + 2) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      nlinarith
    have hstep_mid : 1 / (4 * Real.log (t + 2) ^ 2) = (1 / 4 : ℝ) / Real.log (t + 2) ^ 2 := by
      ring
    calc
      1 / (4 * Real.log (M + 2) ^ 2)
        ≤ 1 / (4 * Real.log (t + 2) ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) / Real.log (t + 2) ^ 2 := hstep_mid
      _ ≤ (t / (t + 2)) ^ 2 / Real.log (t + 2) ^ 2 := by gcongr
      _ = t / ((t + 2) ^ 2 * Real.log (t + 2) ^ 2) * t := by
          rw [div_pow, div_div]
          ring
  have hlog_ub : Real.log (M + 2) ≤ (k : ℝ) + 1 := by
    have hle : M + 2 ≤ 2 * M := by linarith
    have h1 : Real.log (M + 2) ≤ Real.log (2 * M) := Real.log_le_log (by linarith) hle
    have h2 : Real.log (2 * M) = Real.log 2 + Real.log M :=
      Real.log_mul (by norm_num) (Real.exp_pos k).ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlogM : Real.log M = k := Real.log_exp k
    linarith
  have hk_pow : (k : ℝ) ^ 3 / 6 ≤ M := by
    have := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) 3
    simpa [Nat.factorial] using this
  have hlog_pos : 0 < Real.log (M + 2) := Real.log_pos (by linarith)
  have hM_big : B < M / (8 * (Real.log (M + 2)) ^ 2) := by
    have hden : 8 * (Real.log (M + 2)) ^ 2 ≤ 8 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hstep1 : M / (8 * ((k : ℝ) + 1) ^ 2) ≤ M / (8 * (Real.log (M + 2)) ^ 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hden
    have hstep2 : ((k : ℝ) ^ 3 / 6) / (8 * ((k : ℝ) + 1) ^ 2) ≤ M / (8 * ((k : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_right hk_pow (by positivity)
    have hstep3 : B < ((k : ℝ) ^ 3 / 6) / (8 * ((k : ℝ) + 1) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hk_real : 100 * B + 100 < (k : ℝ) := hk
      nlinarith
    linarith
  have hfinal : ∫ t, gFun t * etaFun M t ≤ B := by
    rw [← hLHS_1d]
    exact (le_abs_self _).trans hRHS_ub
  linarith
