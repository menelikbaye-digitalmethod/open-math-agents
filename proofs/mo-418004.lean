import OMAStatements.S_mo_418004

open MeasureTheory Filter Topology

namespace OMA.S_mo_418004_Proof

private noncomputable def stepFn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private noncomputable def counterexample (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => stepFn (x 0)

private lemma stepFn_measurable : Measurable stepFn := by
  unfold stepFn
  exact Measurable.ite (measurableSet_Ici) measurable_const measurable_const

private lemma stepFn_norm_le (t : ℝ) : ‖stepFn t‖ ≤ 1 := by
  unfold stepFn
  split_ifs <;> norm_num

private lemma locallyIntegrable_counterexample :
    LocallyIntegrable (fun x : Fin 1 → ℝ => stepFn (x 0)) volume := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine IntegrableOn.of_bound ?_ ?_ (1 : ℝ) ?_
  · exact measure_ball_lt_top
  · exact (stepFn_measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
  · filter_upwards with y
    exact stepFn_norm_le (y 0)

private lemma hasBoundedVariation_counterexample :
    OMA.S_mo_418004.HasBoundedVariation 1 (fun x : Fin 1 → ℝ => stepFn (x 0)) := by
  refine ⟨locallyIntegrable_counterexample, 2, ?_⟩
  intro φ hφ_diff hφ_supp hφ_bound
  let ψ : ℝ → ℝ := fun t => φ (fun _ => t) 0
  have h_const_diff : ContDiff ℝ 1 (fun t : ℝ => (fun _ : Fin 1 => t)) :=
    contDiff_pi.mpr (fun _ => contDiff_id)
  have hψ_diff : ContDiff ℝ 1 ψ :=
    (contDiff_pi.mp (hφ_diff.comp h_const_diff)) 0
  have hψ_deriv_cont : Continuous (deriv ψ) :=
    hψ_diff.continuous_deriv le_rfl
  have hψ_differentiable : Differentiable ℝ ψ :=
    hψ_diff.differentiable one_ne_zero
  have h_fderiv_eq : ∀ t : ℝ,
      fderiv ℝ φ (fun _ => t) (Pi.single (0 : Fin 1) (1 : ℝ)) 0 = deriv ψ t := by
    intro t
    have h1 : HasFDerivAt (fun s : ℝ => (fun _ : Fin 1 => s))
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) t :=
      hasFDerivAt_pi.mpr (fun _ => hasFDerivAt_id t)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (fun _ => t)) (fun _ => t) :=
      (hφ_diff.differentiable one_ne_zero (fun _ => t)).hasFDerivAt
    have h3 : HasFDerivAt (fun s : ℝ => φ (fun _ => s))
        ((fderiv ℝ φ (fun _ => t)).comp
          (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)) t :=
      h2.comp t h1
    have h4 : HasDerivAt (fun s : ℝ => φ (fun _ => s))
        (fderiv ℝ φ (fun _ => t) (Pi.single (0 : Fin 1) (1 : ℝ))) t := by
      have h4' := h3.hasDerivAt
      have heq : ((fderiv ℝ φ (fun _ => t)).comp
          (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) =
          fderiv ℝ φ (fun _ => t) (Pi.single (0 : Fin 1) (1 : ℝ)) := by
        simp only [ContinuousLinearMap.comp_apply]
        congr 1
        ext i
        fin_cases i
        simp
      rw [heq] at h4'
      exact h4'
    have h5 : HasDerivAt ψ (fderiv ℝ φ (fun _ => t) (Pi.single (0 : Fin 1) (1 : ℝ)) 0) t :=
      (hasDerivAt_pi.mp h4) 0
    exact h5.deriv.symm
  have h_int_eq :
      (∫ x : Fin 1 → ℝ, stepFn (x 0) * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i) =
      ∫ t : ℝ, stepFn t * deriv ψ t := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    rw [← hmp.integral_comp' (g := fun t : ℝ => stepFn t * deriv ψ t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : (fun _ : Fin 1 => x 0) = x := by
      ext i
      fin_cases i
      rfl
    simp only [MeasurableEquiv.funUnique_apply, Fin.sum_univ_one]
    rw [← hx, h_fderiv_eq (x 0)]
  rw [h_int_eq]
  have hψ_supp : HasCompactSupport ψ := by
    have hclosed : IsClosedEmbedding (fun t : ℝ => (fun _ : Fin 1 => t)) :=
      (Homeomorph.funUnique (Fin 1) ℝ).symm.isClosedEmbedding
    have hφ_comp : HasCompactSupport (fun t : ℝ => φ (fun _ => t)) :=
      hφ_supp.comp_isClosedEmbedding hclosed
    exact hφ_comp.comp_left (g := fun v : Fin 1 → ℝ => v 0) rfl
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → ψ t = 0 := by
    obtain ⟨K, hK⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max K 1 + 1, by positivity, fun t ht => ?_⟩
    by_contra hne
    have ht_mem : t ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
    have ht_ball := hK ht_mem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_ball
    linarith [le_max_left K 1]
  have hψ_deriv_zero : ∀ t : ℝ, R < |t| → deriv ψ t = 0 := by
    intro t ht
    have h_ev : ψ =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {s : ℝ | R < |s|} :=
        isOpen_lt continuous_const continuous_abs
      refine Filter.eventually_of_mem (hopen.mem_nhds ht) ?_
      intro s hs
      exact hR_supp s (le_of_lt hs)
    rw [h_ev.deriv_eq]
    simp
  have h_integral_eq_Ioc :
      (∫ t : ℝ, stepFn t * deriv ψ t) = ∫ t in Set.Ioc (-R) R, stepFn t * deriv ψ t := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards with t
    by_cases ht : t ∈ Set.Ioc (-R) R
    · simp [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht]
      by_cases h_eq : t = -R
      · subst h_eq
        have hne_ae : deriv ψ (-R) = 0 := by
          have hlim : Tendsto (deriv ψ) (nhdsWithin (-R) (Set.Iio (-R))) (nhds (deriv ψ (-R))) :=
            hψ_deriv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hzero : Tendsto (deriv ψ) (nhdsWithin (-R) (Set.Iio (-R))) (nhds 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [Set.mem_Iio] at hs
            have : R < |s| := by
              rw [abs_of_neg (by linarith)]
              linarith
            exact (hψ_deriv_zero s this).symm
          exact tendsto_nhds_unique hlim hzero
        simp [hne_ae]
      · have hgt : R < |t| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · have : t < -R := lt_of_le_of_ne h1 h_eq
            rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            exact h2
        simp [hψ_deriv_zero t hgt]
  rw [h_integral_eq_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hint1 : IntervalIntegrable (fun t => stepFn t * deriv ψ t) volume (-R) 0 := by
    have h_ae : Set.EqOn (fun t => stepFn t * deriv ψ t) (fun t => -deriv ψ t) (Set.Ioo (-R) 0) := by
      intro t ht
      simp only [stepFn, if_neg (not_le.mpr ht.2)]
      ring
    have hint_neg : IntervalIntegrable (fun t => -deriv ψ t) volume (-R) 0 :=
      (hψ_deriv_cont.neg).intervalIntegrable (-R) 0
    refine hint_neg.congr_ae ?_
    have hdiff : ∀ᵐ t ∂volume.restrict (Set.uIoc (-R) 0), t ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht _
      exact ht
    filter_upwards [hdiff, ae_restrict_mem measurableSet_uIoc] with t ht_ne ht_mem
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at ht_mem
    exact (h_ae ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩).symm
  have hint2 : IntervalIntegrable (fun t => stepFn t * deriv ψ t) volume 0 R := by
    have hint_pos : IntervalIntegrable (fun t => deriv ψ t) volume 0 R :=
      hψ_deriv_cont.intervalIntegrable 0 R
    refine hint_pos.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht_mem
    rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at ht_mem
    simp [stepFn, if_pos (le_of_lt ht_mem.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hval1 : (∫ t in (-R)..0, stepFn t * deriv ψ t) = -ψ 0 := by
    have hcongr : (∫ t in (-R)..0, stepFn t * deriv ψ t) = ∫ t in (-R)..0, -deriv ψ t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht_ne ht_mem
      rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at ht_mem
      have hlt : t < 0 := lt_of_le_of_ne ht_mem.2 ht_ne
      simp [stepFn, if_neg (not_le.mpr hlt)]
    rw [hcongr, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hψ_differentiable x)
      (hψ_deriv_cont.intervalIntegrable (-R) 0)]
    have hψ_negR : ψ (-R) = 0 := hR_supp (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    rw [hψ_negR]
    ring
  have hval2 : (∫ t in (0 : ℝ)..R, stepFn t * deriv ψ t) = -ψ 0 := by
    have hcongr : (∫ t in (0 : ℝ)..R, stepFn t * deriv ψ t) = ∫ t in (0 : ℝ)..R, deriv ψ t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht_mem
      rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at ht_mem
      simp [stepFn, if_pos (le_of_lt ht_mem.1)]
    rw [hcongr]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hψ_differentiable x)
      (hψ_deriv_cont.intervalIntegrable 0 R)]
    have hψ_R : ψ R = 0 := hR_supp R (by rw [abs_of_pos hR_pos])
    rw [hψ_R]
    ring
  rw [hval1, hval2]
  have hψ0_sq : (ψ 0) ^ 2 ≤ 1 := by
    have hb := hφ_bound (fun _ => 0)
    simpa [ψ, Fin.sum_univ_one] using hb
  have hψ0_abs : |ψ 0| ≤ 1 := by
    have : |ψ 0| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hψ0_sq
    nlinarith [abs_nonneg (ψ 0)]
  calc |(-ψ 0) + (-ψ 0)| = 2 * |ψ 0| := by
        rw [show (-ψ 0) + (-ψ 0) = (-2) * ψ 0 by ring, abs_mul]
        norm_num
    _ ≤ 2 * 1 := by linarith
    _ = 2 := by ring

private lemma uniformlyElliptic_counterexample :
    OMA.S_mo_418004.UniformlyElliptic 1 1 counterexample := by
  refine ⟨zero_lt_one, fun x ξ => ?_⟩
  simp only [counterexample, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_one, one_mul]
  have hsq : stepFn (x 0) * stepFn (x 0) = 1 := by
    unfold stepFn
    split_ifs <;> norm_num
  have : ξ 0 * (stepFn (x 0) * stepFn (x 0) * ξ 0) = ξ 0 * ξ 0 := by
    rw [hsq, one_mul]
  linarith

private lemma continuous_of_locallyLipschitz (f : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
    (hf : OMA.S_mo_418004.IsLocallyLipschitz 1 f) :
    Continuous (fun t : ℝ => f (fun _ => t) 0 0) := by
  have hcont : Continuous (fun x : Fin 1 → ℝ => f x 0 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, K, hK⟩ := hf 0 0 x
    exact hK.continuousOn.continuousAt hU
  exact hcont.comp (continuous_pi fun _ => continuous_id)

end OMA.S_mo_418004_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418004.main) := by
  intro h
  obtain ⟨c, σn, hLip, hEll, hTend⟩ :=
    h 1 le_rfl OMA.S_mo_418004_Proof.counterexample
      (fun i j => by
        fin_cases i; fin_cases j
        exact OMA.S_mo_418004_Proof.hasBoundedVariation_counterexample)
      ⟨1, OMA.S_mo_418004_Proof.uniformlyElliptic_counterexample⟩
  have hvol_top : ∀ n : ℕ,
      MeasureTheory.volume
        {x : Fin 1 → ℝ | σn n x ≠ OMA.S_mo_418004_Proof.counterexample x} = ⊤ := by
    intro n
    let g : ℝ → ℝ := fun t => σn n (fun _ => t) 0 0
    have hg_cont : Continuous g :=
      OMA.S_mo_418004_Proof.continuous_of_locallyLipschitz (σn n) (hLip n)
    have hg_ne_zero : ∀ t : ℝ, g t ≠ 0 := by
      intro t ht
      obtain ⟨hc, hell⟩ := hEll n
      have h1 := hell (fun _ => t) (fun _ => 1)
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, mul_one, one_mul] at h1
      change c ≤ g t * g t at h1
      rw [ht, mul_zero] at h1
      linarith
    have hsign : (∀ t : ℝ, 0 < g t) ∨ (∀ t : ℝ, g t < 0) := by
      rcases lt_or_gt_of_ne (hg_ne_zero 0) with h0 | h0
      · right
        intro t
        by_contra hge
        have hge' : 0 ≤ g t := not_lt.mp hge
        have hpos : 0 < g t := lt_of_le_of_ne hge' (Ne.symm (hg_ne_zero t))
        rcases le_total 0 t with hle | hle
        · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g t) := ⟨le_of_lt h0, le_of_lt hpos⟩
          obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hg_cont.continuousOn hmem
          exact hg_ne_zero s hs
        · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g t) := ⟨le_of_lt h0, le_of_lt hpos⟩
          obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hg_cont.continuousOn hmem
          exact hg_ne_zero s hs
      · left
        intro t
        by_contra hle_g
        have hle_g' : g t ≤ 0 := not_lt.mp hle_g
        have hneg : g t < 0 := lt_of_le_of_ne hle_g' (hg_ne_zero t)
        rcases le_total 0 t with hle | hle
        · have hmem : (0 : ℝ) ∈ Set.Icc (g t) (g 0) := ⟨le_of_lt hneg, le_of_lt h0⟩
          obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hg_cont.continuousOn hmem
          exact hg_ne_zero s hs
        · have hmem : (0 : ℝ) ∈ Set.Icc (g t) (g 0) := ⟨le_of_lt hneg, le_of_lt h0⟩
          obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hg_cont.continuousOn hmem
          exact hg_ne_zero s hs
    have hmp : MeasureTheory.MeasurePreserving
        (MeasurableEquiv.funUnique (Fin 1) ℝ) MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    rcases hsign with hpos | hneg
    · have hsub : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Iio (0 : ℝ)) ⊆
          {x : Fin 1 → ℝ | σn n x ≠ OMA.S_mo_418004_Proof.counterexample x} := by
        intro x hx
        simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Iio] at hx
        change x 0 < 0 at hx
        intro heq
        have h00 : σn n x 0 0 = OMA.S_mo_418004_Proof.counterexample x 0 0 :=
          congr_fun (congr_fun heq 0) 0
        have hx_eq : x = (fun _ : Fin 1 => x 0) := by
          ext i; fin_cases i; rfl
        rw [hx_eq] at h00
        have h1 : 0 < g (x 0) := hpos (x 0)
        simp only [g, OMA.S_mo_418004_Proof.counterexample, Matrix.of_apply,
          OMA.S_mo_418004_Proof.stepFn, if_neg (not_le.mpr hx)] at h00 h1
        linarith
      have hmeas : MeasureTheory.volume
          ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Iio (0 : ℝ))) = ⊤ := by
        rw [hmp.measure_preimage (measurableSet_Iio.nullMeasurableSet)]
        exact Real.volume_Iio
      exact top_unique (hmeas ▸ MeasureTheory.measure_mono hsub)
    · have hsub : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ici (0 : ℝ)) ⊆
          {x : Fin 1 → ℝ | σn n x ≠ OMA.S_mo_418004_Proof.counterexample x} := by
        intro x hx
        simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Ici] at hx
        change 0 ≤ x 0 at hx
        intro heq
        have h00 : σn n x 0 0 = OMA.S_mo_418004_Proof.counterexample x 0 0 :=
          congr_fun (congr_fun heq 0) 0
        have hx_eq : x = (fun _ : Fin 1 => x 0) := by
          ext i; fin_cases i; rfl
        rw [hx_eq] at h00
        have h1 : g (x 0) < 0 := hneg (x 0)
        simp only [g, OMA.S_mo_418004_Proof.counterexample, Matrix.of_apply,
          OMA.S_mo_418004_Proof.stepFn, if_pos hx] at h00 h1
        linarith
      have hmeas : MeasureTheory.volume
          ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Ici (0 : ℝ))) = ⊤ := by
        rw [hmp.measure_preimage (measurableSet_Ici.nullMeasurableSet)]
        exact Real.volume_Ici
      exact top_unique (hmeas ▸ MeasureTheory.measure_mono hsub)
  have hconst : Filter.Tendsto (fun _ : ℕ => (⊤ : ENNReal)) Filter.atTop (nhds 0) := by
    simp only [hvol_top] at hTend
    exact hTend
  have heq : (⊤ : ENNReal) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact ENNReal.top_ne_zero heq
