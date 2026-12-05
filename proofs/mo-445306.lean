import OMAStatements.S_mo_445306

open MeasureTheory Filter Topology Laplacian Set OMA.S_mo_445306
open scoped ContDiff

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def pr : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

private theorem pr_apply (x : E1) : pr x = x 0 := rfl

private noncomputable def emE : E1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem emE_apply (x : E1) : emE x = x 0 := rfl

private theorem mp : MeasurePreserving emE volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem single_eq (x : E1) : EuclideanSpace.single 0 (x 0) = x := by
  ext i
  fin_cases i
  simp

private def Om : Set E1 := {x | 0 < x 0 ∧ x 0 < 1}

private theorem Om_eq : Om = emE ⁻¹' Ioo 0 1 := rfl

private theorem setInt (G : ℝ → ℝ) : ∫ x in Om, G (x 0) = ∫ t in Ioo 0 1, G t := by
  rw [Om_eq]
  exact mp.setIntegral_preimage_emb emE.measurableEmbedding G _

private theorem intOn (G : ℝ → ℝ) (hG : IntegrableOn G (Ioo 0 1)) :
    IntegrableOn (fun x : E1 => G (x 0)) Om := by
  rw [Om_eq]
  exact (mp.integrableOn_comp_preimage emE.measurableEmbedding).2 hG

private noncomputable def FF (c t : ℝ) : ℝ := (1 - Real.exp (-c * t)) / c

private theorem FF_hasDeriv {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (FF c) (Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun t => -c * t) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 := ((h1.exp).const_sub 1).div_const c
  have : -(Real.exp (-c * t) * -c) / c = Real.exp (-c * t) := by field_simp
  rw [this] at h2
  exact h2

private theorem FF_deriv {c : ℝ} (hc : c ≠ 0) : deriv (FF c) = fun t => Real.exp (-c * t) := by
  funext t; exact (FF_hasDeriv hc t).deriv

private theorem exp_hasDeriv (c t : ℝ) :
    HasDerivAt (fun t => Real.exp (-c * t)) (-c * Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun t => -c * t) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  convert h1.exp using 1
  ring

private theorem FF_deriv2 {c : ℝ} (hc : c ≠ 0) :
    deriv (deriv (FF c)) = fun t => -c * Real.exp (-c * t) := by
  rw [FF_deriv hc]; funext t; exact (exp_hasDeriv c t).deriv

private theorem FF_smooth (c : ℝ) : ContDiff ℝ ∞ (FF c) := by
  unfold FF; fun_prop

private theorem fd_eq {c : ℝ} (hc : c ≠ 0) (x : E1) :
    fderiv ℝ (fun y : E1 => FF c (y 0)) x (basisVec 0) = Real.exp (-c * x 0) := by
  have : (fun y : E1 => FF c (y 0)) = FF c ∘ pr := rfl
  rw [this, fderiv_comp x ((FF_hasDeriv hc _).differentiableAt) pr.differentiableAt]
  simp [pr.fderiv, pr_apply, basisVec]
  rw [(FF_hasDeriv hc _).deriv]
  ring_nf

private theorem lap_eq {c : ℝ} (hc : c ≠ 0) (x : E1) :
    Δ (fun y : E1 => FF c (y 0)) x = -c * Real.exp (-c * x 0) := by
  have : (fun y : E1 => FF c (y 0)) = FF c ∘ pr := rfl
  rw [this, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one]
  rw [pr.iteratedFDeriv_comp_right (FF_smooth c) x (WithTop.coe_le_coe.2 le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h1 : (fun i : Fin 2 => pr (![EuclideanSpace.basisFun (Fin 1) ℝ 0,
      EuclideanSpace.basisFun (Fin 1) ℝ 0] i)) = fun _ => (1 : ℝ) := by
    funext i; fin_cases i <;> simp [pr_apply]
  rw [h1, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one,
    FF_deriv2 hc, pr_apply]

private theorem Om_eq' : Om = pr ⁻¹' Ioo 0 1 := rfl

private theorem Om_open : IsOpen Om := by
  rw [Om_eq']; exact isOpen_Ioo.preimage pr.continuous

private theorem Om_fin : volume Om < ⊤ := by
  rw [Om_eq, mp.measure_preimage_equiv]; simp

private theorem smul_basis (x : E1) : (x 0) • basisVec (0 : Fin 1) = x := by
  ext i; fin_cases i; simp [basisVec]

private theorem Om_lip : IsBoundedLipschitzDomain Om := by
  refine ⟨Om_open, ⟨⟨(1/2 : ℝ) • basisVec 0, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [Om, basisVec]; norm_num
  · rw [Om_eq']
    exact ((convex_Ioo (0:ℝ) 1).linear_preimage (pr : E1 →ₗ[ℝ] ℝ)).isPreconnected
  · refine (Metric.isBounded_closedBall (x := (0 : E1)) (r := 1)).subset ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2.le⟩
  · intro p hp
    rw [Om_open.frontier_eq] at hp
    have hcl : closure Om ⊆ pr ⁻¹' Icc 0 1 :=
      closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩) (isClosed_Icc.preimage pr.continuous)
    have h1 := hcl hp.1
    have h2 := hp.2
    simp only [mem_preimage, mem_Icc, pr_apply] at h1
    simp only [Om, mem_setOf_eq, not_and_or, not_lt] at h2
    have hp0 : p 0 = 0 ∨ p 0 = 1 := by
      rcases h2 with h | h
      · left; linarith [h1.1]
      · right; linarith [h1.2]
    rcases hp0 with h0 | h0
    · refine ⟨LinearIsometryEquiv.refl ℝ E1, fun _ => 0, 0, 1, 1/2, one_pos, by norm_num,
        LipschitzWith.const 0, fun z _ => by norm_num, fun x _ hx => ?_⟩
      have hl : Fin.last 0 = (0 : Fin 1) := rfl
      have hA : ((LinearIsometryEquiv.refl ℝ E1) (x - p)) 0 = x 0 - p 0 := rfl
      simp only [hl] at hx ⊢
      rw [hA, h0, sub_zero] at hx ⊢
      rw [abs_lt] at hx
      simp only [Om, mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith⟩
    · refine ⟨LinearIsometryEquiv.neg ℝ, fun _ => 0, 0, 1, 1/2, one_pos, by norm_num,
        LipschitzWith.const 0, fun z _ => by norm_num, fun x _ hx => ?_⟩
      have hl : Fin.last 0 = (0 : Fin 1) := rfl
      simp only [LinearIsometryEquiv.coe_neg, Pi.neg_apply, hl, PiLp.neg_apply, PiLp.sub_apply,
        h0] at hx ⊢
      rw [abs_lt] at hx
      simp only [Om, mem_setOf_eq]
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨by linarith, by linarith⟩

private theorem weak_one (φ : E1 → ℝ) (hφ : IsTestFunction Om φ) :
    ∫ x in Om, (1 : ℝ) * fderiv ℝ φ x (basisVec 0) = 0 := by
  obtain ⟨hs, -, hsupp⟩ := hφ
  set b : E1 := basisVec 0
  have hD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (t • b)) (fderiv ℝ φ (t • b) b) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t • b) ((1 : ℝ) • b) t := (hasDerivAt_id t).smul_const b
    rw [one_smul] at h1
    exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous (fun t : ℝ => fderiv ℝ φ (t • b) b) := by
    have := hs.continuous_fderiv (by simp)
    fun_prop
  have heq : (fun x : E1 => (1 : ℝ) * fderiv ℝ φ x b) =
      fun x : E1 => (fun t : ℝ => fderiv ℝ φ (t • b) b) (x 0) := by
    funext x; simp only [one_mul]; rw [smul_basis]
  rw [heq, setInt (fun t => fderiv ℝ φ (t • b) b), integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcont.intervalIntegrable _ _)]
  have z1 : φ ((1 : ℝ) • b) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h; have := (hsupp h).2; simp [b, basisVec] at this
  have z0 : φ ((0 : ℝ) • b) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h; have := (hsupp h).1; simp at this
  simp only [z1, z0, sub_zero]

private theorem eLp_tend (u : ℕ → E1 → ℝ) (hm : ∀ k, Continuous (u k))
    (hb : ∀ k, ∀ x ∈ Om, |u k x| ≤ 1) (hl : ∀ x ∈ Om, Tendsto (fun k => u k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k) 2 (volume.restrict Om)) atTop (𝓝 0) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  have hmeas : MeasurableSet Om := Om_open.measurableSet
  have hlin : Tendsto (fun k => ∫⁻ x in Om, ‖u k x‖ₑ ^ ((2 : ENNReal).toReal)) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict Om) (fun _ => 1)
      (F := fun k x => ‖u k x‖ₑ ^ ((2 : ENNReal).toReal)) (f := fun _ => 0)
      (fun k => ((hm k).enorm.measurable.pow_const _))
      (fun k => by
        refine (ae_restrict_iff' hmeas).2 (Eventually.of_forall fun x hx => ?_)
        apply ENNReal.rpow_le_one _ (by simp)
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (hb k x hx))
      (by simpa using Om_fin.ne)
      (by
        rw [ae_restrict_iff' hmeas]
        refine Eventually.of_forall fun x hx => ?_
        have h1 := ((ENNReal.continuous_rpow_const (y := (2 : ENNReal).toReal)).tendsto _).comp
          ((continuous_enorm.tendsto _).comp (hl x hx))
        simpa [Function.comp_def] using h1)
    simpa using this
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ENNReal).toReal)).tendsto _).comp hlin
  simpa [Function.comp_def] using h2

private theorem int_lap {c : ℝ} (hc : c ≠ 0) :
    ∫ x in Om, (1 : ℝ) * Δ (fun y : E1 => FF c (y 0)) x = Real.exp (-c) - 1 := by
  have heq : (fun x : E1 => (1 : ℝ) * Δ (fun y : E1 => FF c (y 0)) x) =
      fun x : E1 => (fun t => -c * Real.exp (-c * t)) (x 0) := by
    funext x; rw [lap_eq hc, one_mul]
  rw [heq, setInt (fun t => -c * Real.exp (-c * t)), integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => exp_hasDeriv c t)
      ((by fun_prop : Continuous fun t => -c * Real.exp (-c * t)).intervalIntegrable _ _)]
  simp

private theorem int_on {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun x : E1 => (1 : ℝ) * Δ (fun y : E1 => FF c (y 0)) x) Om := by
  have heq : (fun x : E1 => (1 : ℝ) * Δ (fun y : E1 => FF c (y 0)) x) =
      fun x : E1 => (fun t => -c * Real.exp (-c * t)) (x 0) := by
    funext x; rw [lap_eq hc, one_mul]
  rw [heq]
  exact intOn _ (((by fun_prop : Continuous fun t => -c * Real.exp (-c * t)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445306.main) := by
  intro H
  have hc : ∀ k : ℕ, ((k : ℝ) + 1) ≠ 0 := fun k => by positivity
  have hmeas : MeasurableSet Om := Om_open.measurableSet
  haveI : IsFiniteMeasure (volume.restrict Om) := isFiniteMeasure_restrict.2 Om_fin.ne
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have hH : IsH1 Om (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨memLp_const 0, fun i => ⟨memLp_const 0, fun φ _ => by simp⟩⟩
  have hL : IsWeakLaplacian Om (fun _ => 0) (fun _ => 0) := fun φ _ => by simp
  have hsm : ∀ k : ℕ, ContDiffOn ℝ ∞ (fun y : E1 => FF ((k : ℝ) + 1) (y 0)) Om := fun k =>
    ((FF_smooth _).comp pr.contDiff).contDiffOn
  have hcv0 : Tendsto (fun k : ℕ => eLpNorm (fun x : E1 => FF ((k : ℝ) + 1) (x 0) - 0) 2
      (volume.restrict Om)) atTop (𝓝 0) := by
    refine eLp_tend _ (fun k => by unfold FF; fun_prop) (fun k x hx => ?_) (fun x hx => ?_)
    · have hx0 := hx.1
      have he : Real.exp (-((k : ℝ) + 1) * x 0) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have he' := Real.exp_pos (-((k : ℝ) + 1) * x 0)
      rw [sub_zero, abs_le]; unfold FF
      constructor
      · have : 0 ≤ (1 - Real.exp (-((k : ℝ) + 1) * x 0)) / ((k : ℝ) + 1) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      · rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    · have hx0 := hx.1
      refine squeeze_zero (fun k => ?_) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      · have he : Real.exp (-((k : ℝ) + 1) * x 0) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        rw [sub_zero]; unfold FF
        exact div_nonneg (by linarith) (by positivity)
      · have he' := Real.exp_pos (-((k : ℝ) + 1) * x 0)
        rw [sub_zero]; unfold FF
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcv1 : ∀ i : Fin 1, Tendsto (fun k : ℕ => eLpNorm (fun x : E1 =>
      fderiv ℝ (fun y : E1 => FF ((k : ℝ) + 1) (y 0)) x (basisVec i) - (fun _ _ => (0 : ℝ)) i x) 2
      (volume.restrict Om)) atTop (𝓝 0) := by
    intro i
    obtain rfl := h0 i
    simp_rw [fd_eq (hc _), sub_zero]
    refine eLp_tend _ (fun k => by fun_prop) (fun k x hx => ?_) (fun x hx => ?_)
    · have hx0 := hx.1
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    · have hx0 := hx.1
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * x 0) atTop atTop :=
        Tendsto.atTop_mul_const hx0
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      have h3 : (fun k : ℕ => Real.exp (-((k : ℝ) + 1) * x 0)) =
          fun k : ℕ => Real.exp (-(((k : ℝ) + 1) * x 0)) := by
        funext k; rw [neg_mul]
      rw [h3]; exact h2
  have hg : IsH1 Om (fun _ => 1) (fun _ _ => 0) := by
    refine ⟨memLp_const 1, fun i => ⟨memLp_const 0, fun φ hφ => ?_⟩⟩
    obtain rfl := h0 i
    rw [weak_one φ hφ]; simp
  have := H 0 Om Om_lip (fun _ => 0) (fun _ _ => 0) (fun _ => 0) hH (memLp_const 0) hL
    (fun k y => FF ((k : ℝ) + 1) (y 0)) hsm hcv0 hcv1 (fun _ => 1) (fun _ _ => 0) hg
    (fun k => int_on (hc k))
  simp_rw [int_lap (hc _)] at this
  have hlim : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) + 1)) - 1) atTop (𝓝 (0 - 1)) := by
    refine Tendsto.sub_const ?_ 1
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have := tendsto_nhds_unique this hlim
  simp at this
