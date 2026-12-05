import OMAStatements.S_mo_402826

namespace OMA.Proof_mo_402826

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Convolution

section Helpers

lemma volume_ball_pos {n : ℕ} (_hn : 1 ≤ n) :
    0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)

lemma volume_ball_lt_top {n : ℕ} :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
  Metric.isBounded_ball.measure_lt_top

lemma upper_bound_inf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      DifferentiableAt ℝ f x → ‖fderiv ℝ f x‖ ≤ 1) :
    ⨅ g ∈ { g : EuclideanSpace ℝ (Fin n) → ℝ |
        ContDiffOn ℝ ∞ g (Metric.ball 0 1) },
      ∫⁻ x in Metric.ball 0 1, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine iInf₂_le_of_le (fun _ => (0 : ℝ)) contDiffOn_const ?_
  calc
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖fderiv ℝ f x - fderiv ℝ (fun _ => (0 : ℝ)) x‖ₑ
      = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖fderiv ℝ f x‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_ball (fun x _ => ?_)
        simp
    _ ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_ball (fun x hx => ?_)
        by_cases hdx : DifferentiableAt ℝ f x
        · rw [enorm_eq_nnnorm, ENNReal.coe_le_one_iff]
          exact_mod_cast hf x hx hdx
        · rw [fderiv_zero_of_not_differentiableAt hdx, enorm_eq_nnnorm]
          simp
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        simp

end Helpers

section CaseOne

private noncomputable def toE1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => t)

private def fromE1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

private lemma toE1_fromE1 (x : EuclideanSpace ℝ (Fin 1)) : toE1 (fromE1 x) = x := by
  ext i
  fin_cases i
  rfl

private lemma fromE1_toE1 (t : ℝ) : fromE1 (toE1 t) = t := rfl

private lemma norm_toE1 (t : ℝ) : ‖toE1 t‖ = |t| := by
  simp [toE1, PiLp.norm_eq_of_L2]
  exact Real.sqrt_sq_eq_abs t

private lemma toE1_smul (t : ℝ) : toE1 t = t • toE1 1 := by
  ext i
  fin_cases i
  simp [toE1]

private noncomputable def fromE1CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toContinuousLinearMap

private lemma fromE1CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : fromE1CLM x = fromE1 x := rfl

private lemma norm_clm_e1 (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    ‖L‖ = |L (toE1 1)| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) (fun v => ?_)
    have hv : v = fromE1 v • toE1 1 := by
      rw [← toE1_smul, toE1_fromE1]
    calc
      ‖L v‖ = ‖L (fromE1 v • toE1 1)‖ := by rw [← hv]
      _ = |fromE1 v| * |L (toE1 1)| := by
          rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      _ = |L (toE1 1)| * ‖v‖ := by
          rw [mul_comm, ← norm_toE1 (fromE1 v), toE1_fromE1]
      _ ≤ |L (toE1 1)| * ‖v‖ := le_rfl
  · simpa [norm_toE1] using L.le_opNorm (toE1 1)

private lemma hasDerivAt_comp_toE1 {f : EuclideanSpace ℝ (Fin 1) → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (toE1 t)) :
    HasDerivAt (f ∘ toE1) (fderiv ℝ f (toE1 t) (toE1 1)) t := by
  have h1 : HasDerivAt toE1 (toE1 1) t := by
    have hfn : (fun s : ℝ => id s • toE1 1) = toE1 := funext fun s => (toE1_smul s).symm
    exact hfn ▸ ((hasDerivAt_id t).smul_const (toE1 1))
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

private lemma deriv_comp_toE1_eq {f : EuclideanSpace ℝ (Fin 1) → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (toE1 t)) :
    deriv (f ∘ toE1) t = fderiv ℝ f (toE1 t) (toE1 1) :=
  (hasDerivAt_comp_toE1 hf).deriv

private lemma contDiff_integral_of_contDiff {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun t => ∫ s in (0 : ℝ)..t, v s) := by
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, v s
  have hderiv : ∀ t, HasDerivAt F (v t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hv.continuous.intervalIntegrable 0 t)
      (hv.continuous.stronglyMeasurableAtFilter _ _)
      hv.continuous.continuousAt
  have hdiff : Differentiable ℝ F := fun t => (hderiv t).differentiableAt
  have hdeq : deriv F = v := funext fun t => (hderiv t).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨hdiff, ?_⟩
  rwa [hdeq]

private noncomputable def e1MeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1MeasEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    e1MeasEquiv x = fromE1 x := rfl

private lemma volume_preserving_e1MeasEquiv :
    MeasurePreserving e1MeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).symm
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp h1

lemma case_one_inf_zero (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1)), DifferentiableAt ℝ f x)
    (hf_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      DifferentiableAt ℝ f x → ‖fderiv ℝ f x‖ ≤ 1) :
    ⨅ g ∈ { g : EuclideanSpace ℝ (Fin 1) → ℝ |
        ContDiffOn ℝ ∞ g (Metric.ball 0 1) },
      ∫⁻ x in Metric.ball 0 1, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  rw [zero_add]
  let f₁ : ℝ → ℝ := f ∘ toE1
  let u₀ : ℝ → ℝ := Set.indicator (Ioo (-1) 1) (deriv f₁)
  have hu₀_meas : Measurable u₀ :=
    (measurable_deriv f₁).indicator measurableSet_Ioo
  have hu₀_bd : ∀ t, ‖u₀ t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [u₀, Set.indicator_of_mem ht]
      by_cases hdf : DifferentiableAt ℝ f (toE1 t)
      · rw [deriv_comp_toE1_eq hdf, Real.norm_eq_abs, ← norm_clm_e1]
        refine hf_bd (toE1 t) ?_ hdf
        rw [Metric.mem_ball, dist_zero_right, norm_toE1, abs_lt]
        exact ht
      · have hdf₁ : ¬ DifferentiableAt ℝ f₁ t := by
          intro h
          apply hdf
          have heq : f = f₁ ∘ fromE1CLM := funext fun x => by
            simp [f₁, fromE1CLM_apply, toE1_fromE1]
          rw [heq]
          exact h.comp (toE1 t) fromE1CLM.differentiableAt
        simp [deriv_zero_of_not_differentiableAt hdf₁]
    · simp [u₀, Set.indicator_of_notMem ht]
  have hu₀_int : Integrable u₀ volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1) 1) volume :=
      integrableOn_const (by simp)
    have hion : IntegrableOn u₀ (Ioo (-1) 1) volume :=
      hconst.mono' hu₀_meas.aestronglyMeasurable.restrict (ae_of_all _ fun t => hu₀_bd t)
    have hu₀_idem : (Ioo (-1 : ℝ) 1).indicator u₀ = u₀ :=
      Set.indicator_eq_self.mpr Set.support_indicator_subset
    rw [← hu₀_idem]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr hion
  let b : ℕ → ContDiffBump (0 : ℝ) := fun k =>
    ⟨1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  let v : ℕ → ℝ → ℝ := fun k =>
    ((b k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  have hv_cd : ∀ k, ContDiff ℝ ∞ (v k) := fun k =>
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (b k).hasCompactSupport_normed ((b k).contDiff_normed (n := (⊤ : ℕ∞)))
      hu₀_int.locallyIntegrable
  have hv_bd : ∀ k t, ‖v k t‖ ≤ 1 := fun k t => by
    have hex : ConvolutionExistsAt ((b k).normed volume) u₀ t
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      (b k).hasCompactSupport_normed.convolutionExists_left _
        ((b k).contDiff_normed (n := 1)).continuous hu₀_int.locallyIntegrable t
    calc
      ‖v k t‖ = ‖∫ y, (b k).normed volume y * u₀ (t - y)‖ := rfl
      _ ≤ ∫ y, ‖(b k).normed volume y * u₀ (t - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (b k).normed volume y := by
          refine integral_mono hex.integrable.norm (b k).integrable_normed (fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg ((b k).nonneg_normed y)]
          exact mul_le_of_le_one_right ((b k).nonneg_normed y) (hu₀_bd _)
      _ = 1 := (b k).integral_normed
  have hv_rOut : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := by
    simpa [b, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0))
  have hv_ratio : ∀ᶠ k in atTop, (b k).rOut ≤ 2 * (b k).rIn := by
    refine Eventually.of_forall (fun k => ?_)
    dsimp [b]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc
      1 / ((k : ℝ) + 1) ≤ 2 / ((k : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        linarith
      _ = 2 * (1 / ((k : ℝ) + 2)) := by ring
  have hv_ae : ∀ᵐ t ∂volume, Tendsto (fun k => v k t) atTop (𝓝 (u₀ t)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hv_rOut hv_ratio hu₀_int.locallyIntegrable
  have hv_int_tendsto :
      Tendsto (fun k => ∫ t in Ioo (-1 : ℝ) 1, ‖v k t - u₀ t‖) atTop (𝓝 0) := by
    have hbound : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioo (-1) 1) volume :=
      integrableOn_const (by simp)
    have h0 : ∫ t in Ioo (-1 : ℝ) 1, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun k => ((hv_cd k).continuous.aestronglyMeasurable.sub hu₀_meas.aestronglyMeasurable).norm)
      hbound ?_ ?_
    · refine fun k => ae_of_all _ (fun t => ?_)
      calc
        ‖‖v k t - u₀ t‖‖ = ‖v k t - u₀ t‖ := norm_norm _
        _ ≤ ‖v k t‖ + ‖u₀ t‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hv_bd k t) (hu₀_bd t)
        _ = 2 := by norm_num
    · refine ae_restrict_of_ae ?_
      filter_upwards [hv_ae] with t ht
      simpa using (ht.sub (tendsto_const_nhds (x := u₀ t))).norm
  have hv_lint :
      Tendsto (fun k => ∫⁻ t in Ioo (-1 : ℝ) 1, ‖u₀ t - v k t‖ₑ) atTop (𝓝 0) := by
    have hof : Tendsto (fun k => ENNReal.ofReal (∫ t in Ioo (-1 : ℝ) 1, ‖v k t - u₀ t‖))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hv_int_tendsto
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr (fun k => ?_)
    have hint : IntegrableOn (fun t => ‖v k t - u₀ t‖) (Ioo (-1) 1) volume :=
      ((integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
        (((hv_cd k).continuous.aestronglyMeasurable.sub hu₀_meas.aestronglyMeasurable).norm.restrict)
        (ae_of_all _ fun t => by
          simpa using ((norm_sub_le (v k t) (u₀ t)).trans (add_le_add (hv_bd k t) (hu₀_bd t))).trans_eq
            (by norm_num)))
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => norm_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
    rw [norm_sub_rev, ← ofReal_norm]
  obtain ⟨k, hk⟩ := (hv_lint.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
  let g₁ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, v k s
  have hg₁_cd : ContDiff ℝ ∞ g₁ := contDiff_integral_of_contDiff (hv_cd k)
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := g₁ ∘ fromE1CLM
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 1) :=
    (hg₁_cd.comp fromE1CLM.contDiff).contDiffOn
  refine iInf₂_le_of_le g hg_cd ?_
  have hpre : e1MeasEquiv ⁻¹' Ioo (-1 : ℝ) 1 = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext x
    rw [Set.mem_preimage, e1MeasEquiv_apply, Metric.mem_ball, dist_zero_right,
      ← toE1_fromE1 x, norm_toE1, toE1_fromE1, abs_lt]
    rfl
  have hg_deriv : ∀ t, HasDerivAt g₁ (v k t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      ((hv_cd k).continuous.intervalIntegrable 0 t)
      ((hv_cd k).continuous.stronglyMeasurableAtFilter _ _)
      (hv_cd k).continuous.continuousAt
  have hfg_ae :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
        ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ ≤ ‖u₀ (e1MeasEquiv x) - v k (e1MeasEquiv x)‖ₑ := by
    filter_upwards [hf_ae, ae_restrict_mem measurableSet_ball] with x hdx hx
    have hx_mem : fromE1 x ∈ Ioo (-1 : ℝ) 1 := by
      rwa [← hpre, Set.mem_preimage, e1MeasEquiv_apply] at hx
    have hfx : fderiv ℝ f x (toE1 1) = u₀ (e1MeasEquiv x) := by
      dsimp only [u₀]
      rw [e1MeasEquiv_apply, Set.indicator_of_mem hx_mem]
      have heq : toE1 (fromE1 x) = x := toE1_fromE1 x
      have hdx' : DifferentiableAt ℝ f (toE1 (fromE1 x)) := heq ▸ hdx
      rw [deriv_comp_toE1_eq hdx', heq]
    have hgx : fderiv ℝ g x (toE1 1) = v k (e1MeasEquiv x) := by
      have hhas : HasFDerivAt g _ x :=
        (hg_deriv (fromE1 x)).hasFDerivAt.comp x fromE1CLM.hasFDerivAt
      rw [hhas.fderiv]
      simp [e1MeasEquiv_apply, fromE1CLM_apply, fromE1_toE1]
    rw [← ofReal_norm, ← ofReal_norm, norm_clm_e1,
      sub_apply, hfx, hgx, Real.norm_eq_abs]
  calc
    ∫⁻ x in Metric.ball 0 1, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ
      ≤ ∫⁻ x in Metric.ball 0 1, ‖u₀ (e1MeasEquiv x) - v k (e1MeasEquiv x)‖ₑ :=
        lintegral_mono_ae hfg_ae
    _ = ∫⁻ t in Ioo (-1 : ℝ) 1, ‖u₀ t - v k t‖ₑ := by
        rw [← hpre]
        exact volume_preserving_e1MeasEquiv.setLIntegral_comp_preimage_emb
          e1MeasEquiv.measurableEmbedding (fun t => ‖u₀ t - v k t‖ₑ) (Ioo (-1 : ℝ) 1)
    _ ≤ ε := hk.le

end CaseOne

section Cantor

private noncomputable def cantorStep (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 / 3 then (1 / 2) * u (3 * t)
  else if t ≤ 2 / 3 then 1 / 2
  else if t ≤ 1 then 1 / 2 + (1 / 2) * u (3 * t - 2)
  else 1

private noncomputable def cantorSeq : ℕ → ℝ → ℝ
  | 0, t => max 0 (min 1 t)
  | k + 1, t => cantorStep (cantorSeq k) t

private lemma cantorStep_nonneg {u : ℝ → ℝ} (hu0 : ∀ t, 0 ≤ u t) (t : ℝ) :
    0 ≤ cantorStep u t := by
  unfold cantorStep
  split_ifs <;> linarith [hu0 (3 * t), hu0 (3 * t - 2)]

private lemma cantorStep_le_one {u : ℝ → ℝ} (hu1 : ∀ t, u t ≤ 1) (t : ℝ) :
    cantorStep u t ≤ 1 := by
  unfold cantorStep
  split_ifs <;> linarith [hu1 (3 * t), hu1 (3 * t - 2)]

private lemma cantorStep_monotone {u : ℝ → ℝ} (hu_mono : Monotone u)
    (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) : Monotone (cantorStep u) := by
  intro a b hab
  have h0a := hu0 (3 * a)
  have h0b := hu0 (3 * b)
  have h0a2 := hu0 (3 * a - 2)
  have h0b2 := hu0 (3 * b - 2)
  have h1a := hu1 (3 * a)
  have h1b := hu1 (3 * b)
  have h1a2 := hu1 (3 * a - 2)
  have h1b2 := hu1 (3 * b - 2)
  unfold cantorStep
  split_ifs with ha0 ha13 ha23 ha1 hb0 hb13 hb23 hb1
  all_goals try exact le_rfl
  all_goals try linarith
  · exact mul_le_mul_of_nonneg_left (hu_mono (by linarith)) (by norm_num)
  · have h1 := hu_mono (show 3 * a - 2 ≤ 3 * b - 2 by linarith)
    linarith

private lemma cantorStep_continuous {u : ℝ → ℝ} (huc : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) : Continuous (cantorStep u) := by
  have hc4 : Continuous (fun t : ℝ =>
      if t ≤ 1 then 1 / 2 + (1 / 2) * u (3 * t - 2) else 1) := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.add (continuous_const.mul
        (huc.comp ((continuous_const.mul continuous_id).sub continuous_const)))).continuousOn
      continuousOn_const (fun t ht => ?_)
    subst t
    norm_num [hu1]
  have hc3 : Continuous (fun t : ℝ =>
      if t ≤ 2 / 3 then 1 / 2
      else if t ≤ 1 then 1 / 2 + (1 / 2) * u (3 * t - 2)
      else 1) := by
    refine continuous_if_le continuous_id continuous_const continuousOn_const hc4.continuousOn
      (fun t ht => ?_)
    subst t
    rw [if_pos (by norm_num)]
    norm_num [hu0]
  have hc2 : Continuous (fun t : ℝ =>
      if t ≤ 1 / 3 then (1 / 2) * u (3 * t)
      else if t ≤ 2 / 3 then 1 / 2
      else if t ≤ 1 then 1 / 2 + (1 / 2) * u (3 * t - 2)
      else 1) := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.mul (huc.comp (continuous_const.mul continuous_id))).continuousOn
      hc3.continuousOn (fun t ht => ?_)
    subst t
    rw [if_pos (by norm_num)]
    norm_num [hu1]
  unfold cantorStep
  refine continuous_if_le continuous_id continuous_const continuousOn_const hc2.continuousOn
    (fun t ht => ?_)
  subst t
  rw [if_pos (by norm_num)]
  norm_num [hu0]

private lemma cantorStep_zero {u : ℝ → ℝ} (ht : t ≤ 0) : cantorStep u t = 0 := by
  simp [cantorStep, ht]

private lemma cantorStep_one {u : ℝ → ℝ} (hu1 : u 1 = 1) {t : ℝ} (ht : 1 ≤ t) :
    cantorStep u t = 1 := by
  unfold cantorStep
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · linarith
  · have : t = 1 := le_antisymm h4 ht
    subst t
    norm_num [hu1]
  · rfl

private lemma cantorSeq_zero (k : ℕ) {t : ℝ} (ht : t ≤ 0) : cantorSeq k t = 0 := by
  cases k with
  | zero => simp [cantorSeq, ht]
  | succ k => exact cantorStep_zero ht

private lemma cantorSeq_one (k : ℕ) {t : ℝ} (ht : 1 ≤ t) : cantorSeq k t = 1 := by
  induction k generalizing t with
  | zero => simp [cantorSeq, ht]
  | succ k ih => exact cantorStep_one (ih le_rfl) ht

private lemma cantorSeq_nonneg (k : ℕ) (t : ℝ) : 0 ≤ cantorSeq k t := by
  induction k generalizing t with
  | zero => simp [cantorSeq]
  | succ k ih => exact cantorStep_nonneg ih t

private lemma cantorSeq_le_one (k : ℕ) (t : ℝ) : cantorSeq k t ≤ 1 := by
  induction k generalizing t with
  | zero =>
      simp only [cantorSeq, max_le_iff]
      exact ⟨zero_le_one, min_le_left _ _⟩
  | succ k ih => exact cantorStep_le_one ih t

private lemma cantorSeq_monotone (k : ℕ) : Monotone (cantorSeq k) := by
  induction k with
  | zero =>
      intro a b hab
      simp only [cantorSeq]
      exact max_le_max le_rfl (min_le_min le_rfl hab)
  | succ k ih =>
      exact cantorStep_monotone ih (cantorSeq_nonneg k) (cantorSeq_le_one k)

private lemma cantorSeq_continuous (k : ℕ) : Continuous (cantorSeq k) := by
  induction k with
  | zero => exact continuous_const.max (continuous_const.min continuous_id)
  | succ k ih =>
      exact cantorStep_continuous ih (cantorSeq_zero k le_rfl) (cantorSeq_one k le_rfl)

private lemma cantorSeq_dist_succ (k : ℕ) (t : ℝ) :
    |cantorSeq (k + 1) t - cantorSeq k t| ≤ (1 / 2 : ℝ) ^ k := by
  induction k generalizing t with
  | zero =>
      rw [pow_zero]
      have h0 : 0 ≤ cantorSeq 0 t ∧ cantorSeq 0 t ≤ 1 :=
        ⟨cantorSeq_nonneg 0 t, cantorSeq_le_one 0 t⟩
      have h1 : 0 ≤ cantorSeq 1 t ∧ cantorSeq 1 t ≤ 1 :=
        ⟨cantorSeq_nonneg 1 t, cantorSeq_le_one 1 t⟩
      rw [abs_le]
      constructor <;> linarith
  | succ k ih =>
      change |cantorStep (cantorSeq (k + 1)) t - cantorStep (cantorSeq k) t| ≤ (1 / 2 : ℝ) ^ (k + 1)
      unfold cantorStep
      split_ifs
      · simp
      · have := ih (3 * t)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      · simp
      · have := ih (3 * t - 2)
        have heq : (1 / 2 + 1 / 2 * cantorSeq (k + 1) (3 * t - 2)) -
            (1 / 2 + 1 / 2 * cantorSeq k (3 * t - 2)) =
            1 / 2 * (cantorSeq (k + 1) (3 * t - 2) - cantorSeq k (3 * t - 2)) := by ring
        rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      · simp

private noncomputable def cantor (t : ℝ) : ℝ :=
  cantorSeq 0 t + ∑' k, (cantorSeq (k + 1) t - cantorSeq k t)

private lemma cantor_summable (t : ℝ) :
    Summable (fun k => cantorSeq (k + 1) t - cantorSeq k t) := by
  refine Summable.of_norm_bounded (g := fun k => (1 / 2 : ℝ) ^ k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun k => ?_)
  simpa [Real.norm_eq_abs] using cantorSeq_dist_succ k t

private lemma tendsto_cantorSeq (t : ℝ) :
    Tendsto (fun k => cantorSeq k t) atTop (𝓝 (cantor t)) := by
  have hsum := (cantor_summable t).hasSum.tendsto_sum_nat
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (cantorSeq (k + 1) t - cantorSeq k t) =
      cantorSeq N t - cantorSeq 0 t :=
    fun N => Finset.sum_range_sub (fun k => cantorSeq k t) N
  simp_rw [hpart] at hsum
  simpa [cantor, add_sub_cancel] using hsum.const_add (cantorSeq 0 t)

private lemma cantor_continuous : Continuous cantor := by
  refine Continuous.add (cantorSeq_continuous 0) ?_
  refine continuous_tsum (u := fun k : ℕ => (1 / 2 : ℝ) ^ k)
    (fun k => (cantorSeq_continuous (k + 1)).sub (cantorSeq_continuous k))
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) (fun k t => ?_)
  simpa [Real.norm_eq_abs] using cantorSeq_dist_succ k t

private lemma cantor_nonneg (t : ℝ) : 0 ≤ cantor t :=
  ge_of_tendsto (tendsto_cantorSeq t) (Eventually.of_forall fun k => cantorSeq_nonneg k t)

private lemma cantor_le_one (t : ℝ) : cantor t ≤ 1 :=
  le_of_tendsto (tendsto_cantorSeq t) (Eventually.of_forall fun k => cantorSeq_le_one k t)

private lemma cantor_monotone : Monotone cantor := fun _ _ hab =>
  le_of_tendsto_of_tendsto (tendsto_cantorSeq _) (tendsto_cantorSeq _)
    (Eventually.of_forall fun k => cantorSeq_monotone k hab)

private lemma cantor_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : cantor t = 0 := by
  have h0 : Tendsto (fun k => cantorSeq k t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun k => (cantorSeq_zero k ht).symm)
  exact tendsto_nhds_unique (tendsto_cantorSeq t) h0

private lemma cantor_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : cantor t = 1 := by
  have h1 : Tendsto (fun k => cantorSeq k t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun k => (cantorSeq_one k ht).symm)
  exact tendsto_nhds_unique (tendsto_cantorSeq t) h1

private lemma cantor_eq_step (t : ℝ) : cantor t = cantorStep cantor t := by
  have h1 : Tendsto (fun k => cantorSeq (k + 1) t) atTop (𝓝 (cantor t)) :=
    (tendsto_cantorSeq t).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => cantorStep (cantorSeq k) t) atTop (𝓝 (cantorStep cantor t)) := by
    unfold cantorStep
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds.mul (tendsto_cantorSeq (3 * t))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_cantorSeq (3 * t - 2)))
    · exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma hasDerivAt_cantor_ne_zero_mem {t d : ℝ} (hd : HasDerivAt cantor d t)
    (hne : d ≠ 0) : t ∈ Ioo (0 : ℝ) (1 / 3) ∨ t ∈ Ioo (2 / 3 : ℝ) 1 := by
  have hslope := hd.tendsto_slope_zero
  by_cases ht0 : t ≤ 0
  · exfalso
    apply hne
    have hlt : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[<] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_lt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s < 0 := hs
      rw [cantor_eq_zero_of_nonpos ht0, cantor_eq_zero_of_nonpos (by linarith), sub_zero, mul_zero]
    exact tendsto_nhds_unique hlt hzero
  push Not at ht0
  by_cases ht13 : t < 1 / 3
  · exact Or.inl ⟨ht0, ht13⟩
  push Not at ht13
  by_cases ht23 : t < 2 / 3
  · exfalso
    apply hne
    have hgt : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[>] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_gt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / 3 - t by linarith)] with s hs
      have hts1 : 1 / 3 < t + s := by linarith [hs.1]
      have hts2 : t + s ≤ 2 / 3 := by linarith [hs.2]
      have hc1 : cantor t = 1 / 2 := by
        rw [cantor_eq_step]
        unfold cantorStep
        split_ifs with h1 h2 h3
        · linarith
        · have : t = 1 / 3 := le_antisymm h2 ht13
          subst this
          norm_num [cantor_eq_one_of_one_le le_rfl]
        · rfl
        all_goals linarith
      have hc2 : cantor (t + s) = 1 / 2 := by
        rw [cantor_eq_step]
        unfold cantorStep
        split_ifs
        all_goals first | rfl | linarith
      rw [hc1, hc2, sub_self, mul_zero]
    exact tendsto_nhds_unique hgt hzero
  push Not at ht23
  by_cases ht23eq : t = 2 / 3
  · exfalso
    apply hne
    have hlt : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[<] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_lt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 / 3 : ℝ) < 0 by norm_num)] with s hs
      have hc1 : cantor t = 1 / 2 := by
        subst ht23eq
        rw [cantor_eq_step]
        unfold cantorStep
        split_ifs
        all_goals first | rfl | linarith
      have hc2 : cantor (t + s) = 1 / 2 := by
        rw [cantor_eq_step]
        unfold cantorStep
        split_ifs
        all_goals first | rfl | linarith [hs.1, hs.2]
      rw [hc1, hc2, sub_self, mul_zero]
    exact tendsto_nhds_unique hlt hzero
  have ht23gt : 2 / 3 < t := lt_of_le_of_ne ht23 (Ne.symm ht23eq)
  by_cases ht1 : t < 1
  · exact Or.inr ⟨ht23gt, ht1⟩
  push Not at ht1
  exfalso
  apply hne
  have hgt : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[>] 0) (𝓝 d) :=
    hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_gt hs))
  have hzero : Tendsto (fun s : ℝ => s⁻¹ * (cantor (t + s) - cantor t)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    rw [cantor_eq_one_of_one_le ht1, cantor_eq_one_of_one_le (by linarith), sub_self, mul_zero]
  exact tendsto_nhds_unique hgt hzero

private lemma cantor_ternary_interval (m : ℕ) :
    ∀ t d : ℝ, HasDerivAt cantor d t → d ≠ 0 →
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ 1 ∧
        b - a = (1 / 3 : ℝ) ^ m ∧ cantor b - cantor a = (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
      intro t d hd hne
      refine ⟨0, 1, le_rfl, ?_, ?_, le_rfl, by simp, ?_⟩
      · rcases hasDerivAt_cantor_ne_zero_mem hd hne with h | h <;> linarith [h.1, h.2]
      · rcases hasDerivAt_cantor_ne_zero_mem hd hne with h | h <;> linarith [h.1, h.2]
      · rw [cantor_eq_zero_of_nonpos le_rfl, cantor_eq_one_of_one_le le_rfl]
        norm_num
  | succ m ih =>
      intro t d hd hne
      rcases hasDerivAt_cantor_ne_zero_mem hd hne with ⟨ht0, ht13⟩ | ⟨ht23, ht1⟩
      · have heq : ∀ᶠ s in 𝓝 (3 * t), cantor s = 2 * cantor (s / 3) := by
          filter_upwards [Ioo_mem_nhds (by linarith : 0 < 3 * t) (by linarith : 3 * t < 1)] with s hs
          rw [cantor_eq_step (s / 3)]
          unfold cantorStep
          have hs1 : ¬ s / 3 ≤ 0 := by linarith [hs.1]
          have hs2 : s / 3 ≤ 1 / 3 := by linarith [hs.2]
          rw [if_neg hs1, if_pos hs2]
          have hs3 : 3 * (s / 3) = s := by ring
          rw [hs3]
          ring
        have hd3 : HasDerivAt cantor (2 * d / 3) (3 * t) := by
          have hcomp : HasDerivAt (fun s => 2 * cantor (s / 3)) (2 * d / 3) (3 * t) := by
            have hlin : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) (3 * t) := by
              simpa using (hasDerivAt_id (3 * t)).div_const 3
            have ht_eq : (3 * t) / 3 = t := by ring
            have hcomp0 := HasDerivAt.comp (3 * t) (h₂ := cantor) (h := fun s => s / 3)
              (ht_eq ▸ hd) hlin
            have h1 : HasDerivAt (fun s => 2 * cantor (s / 3)) (2 * (d * (1 / 3))) (3 * t) :=
              hcomp0.const_mul 2
            have hdr : 2 * (d * (1 / 3)) = 2 * d / 3 := by ring
            exact hdr ▸ h1
          exact hcomp.congr_of_eventuallyEq heq
        obtain ⟨a', b', ha'0, ha't, htb', hb'1, hlen, hval⟩ :=
          ih (3 * t) (2 * d / 3) hd3 (by intro h; apply hne; linarith)
        refine ⟨a' / 3, b' / 3, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
        · rw [pow_succ']
          linarith
        · have ha_step : cantor (a' / 3) = (1 / 2) * cantor a' := by
            rw [cantor_eq_step]
            unfold cantorStep
            split_ifs with h1 h2
            · have : a' = 0 := by linarith
              subst this; simp [cantor_eq_zero_of_nonpos le_rfl]
            · simp [mul_div_cancel₀]
            all_goals linarith
          have hb_step : cantor (b' / 3) = (1 / 2) * cantor b' := by
            rw [cantor_eq_step]
            unfold cantorStep
            split_ifs with h1 h2
            · linarith
            · simp [mul_div_cancel₀]
            all_goals linarith
          rw [ha_step, hb_step, pow_succ']
          linarith
      · have heq : ∀ᶠ s in 𝓝 (3 * t - 2), cantor s = 2 * cantor ((s + 2) / 3) - 1 := by
          filter_upwards [Ioo_mem_nhds (by linarith : 0 < 3 * t - 2) (by linarith : 3 * t - 2 < 1)]
            with s hs
          rw [cantor_eq_step ((s + 2) / 3)]
          unfold cantorStep
          have h1 : ¬ (s + 2) / 3 ≤ 0 := by linarith [hs.1]
          have h2 : ¬ (s + 2) / 3 ≤ 1 / 3 := by linarith [hs.1]
          have h3 : ¬ (s + 2) / 3 ≤ 2 / 3 := by linarith [hs.1]
          have h4 : (s + 2) / 3 ≤ 1 := by linarith [hs.2]
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hs3 : 3 * ((s + 2) / 3) - 2 = s := by ring
          rw [hs3]
          ring
        have hd3 : HasDerivAt cantor (2 * d / 3) (3 * t - 2) := by
          have hcomp : HasDerivAt (fun s => 2 * cantor ((s + 2) / 3) - 1) (2 * d / 3) (3 * t - 2) := by
            have hlin : HasDerivAt (fun s : ℝ => (s + 2) / 3) (1 / 3) (3 * t - 2) := by
              simpa using ((hasDerivAt_id (3 * t - 2)).add_const 2).div_const 3
            have ht_eq : (3 * t - 2 + 2) / 3 = t := by ring
            have hcomp0 := HasDerivAt.comp (3 * t - 2) (h₂ := cantor) (h := fun s => (s + 2) / 3)
              (ht_eq ▸ hd) hlin
            have hsub : HasDerivAt (fun s => 2 * cantor ((s + 2) / 3) - 1) (2 * (d * (1 / 3)))
                (3 * t - 2) := (hcomp0.const_mul 2).sub_const 1
            have hdr : 2 * (d * (1 / 3)) = 2 * d / 3 := by ring
            exact hdr ▸ hsub
          exact hcomp.congr_of_eventuallyEq heq
        obtain ⟨a', b', ha'0, ha't, htb', hb'1, hlen, hval⟩ :=
          ih (3 * t - 2) (2 * d / 3) hd3 (by intro h; apply hne; linarith)
        refine ⟨(a' + 2) / 3, (b' + 2) / 3, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
        · rw [pow_succ']
          linarith
        · have ha_step : cantor ((a' + 2) / 3) = 1 / 2 + (1 / 2) * cantor a' := by
            rw [cantor_eq_step]
            unfold cantorStep
            split_ifs with h1 h2 h3 h4
            · linarith
            · linarith
            · have : a' = 0 := by linarith
              subst this; simp [cantor_eq_zero_of_nonpos le_rfl]
            · ring
            · linarith
          have hb_step : cantor ((b' + 2) / 3) = 1 / 2 + (1 / 2) * cantor b' := by
            rw [cantor_eq_step]
            unfold cantorStep
            split_ifs with h1 h2 h3 h4
            · linarith
            · linarith
            · linarith
            · ring
            · have : b' = 1 := by linarith
              subst this; simp [cantor_eq_one_of_one_le le_rfl]; norm_num
          rw [ha_step, hb_step, pow_succ']
          linarith

private lemma cantor_deriv_eq_zero {t d : ℝ} (hd : HasDerivAt cantor d t) : d = 0 := by
  by_contra hne
  have hslope := hd.tendsto_slope_zero
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope 1 zero_lt_one
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  have hpow0 : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm1, hm2⟩ :=
    ((hpow.eventually_gt_atTop (|d| + 1)).and (hpow0.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨a, b, _, hat, htb, _, hlen, hval⟩ := cantor_ternary_interval m t d hd hne
  have hhalf : (1 / 2 : ℝ) ^ (m + 1) ≤ cantor b - cantor t ∨
      (1 / 2 : ℝ) ^ (m + 1) ≤ cantor t - cantor a := by
    by_contra hnot
    push Not at hnot
    rw [pow_succ'] at hnot
    linarith
  have h32 : (1 / 2 : ℝ) ^ (m + 1) / (1 / 3 : ℝ) ^ m = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := by
    have hdiv : (1 / 2 : ℝ) / (1 / 3 : ℝ) = 3 / 2 := by norm_num
    rw [pow_succ', mul_div_assoc, ← div_pow, hdiv]
  rcases hhalf with hb | ha
  · have htb_lt : 0 < b - t := by
      by_contra hle
      have : b = t := le_antisymm (by linarith) htb
      subst this
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity]
    have hdist : dist (b - t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htb_lt]
      linarith
    have hbd := hδ_bound (ne_of_gt htb_lt) hdist
    rw [Real.dist_eq, smul_eq_mul, add_sub_cancel] at hbd
    have hq : |d| + 1 < (b - t)⁻¹ * (cantor b - cantor t) := by
      calc
        |d| + 1 < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := hm1
        _ = (1 / 2 : ℝ) ^ (m + 1) / (1 / 3 : ℝ) ^ m := h32.symm
        _ ≤ (cantor b - cantor t) / (1 / 3 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hb (by positivity)
        _ ≤ (cantor b - cantor t) / (b - t) :=
            div_le_div_of_nonneg_left
              (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity])
              htb_lt (by linarith)
        _ = (b - t)⁻¹ * (cantor b - cantor t) := by rw [div_eq_inv_mul]
    linarith [le_abs_self ((b - t)⁻¹ * (cantor b - cantor t) - d), le_abs_self d]
  · have hat_lt : 0 < t - a := by
      by_contra hle
      have : a = t := le_antisymm hat (by linarith)
      subst this
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity]
    have hdist : dist (a - t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith
    have hbd := hδ_bound (by linarith : a - t ≠ 0) hdist
    rw [Real.dist_eq, smul_eq_mul, add_sub_cancel] at hbd
    have hq : |d| + 1 < (a - t)⁻¹ * (cantor a - cantor t) := by
      have heq : (a - t)⁻¹ * (cantor a - cantor t) = (cantor t - cantor a) / (t - a) := by
        rw [← neg_sub t a, ← neg_sub (cantor t) (cantor a), inv_neg, neg_mul_neg, div_eq_inv_mul]
      rw [heq]
      calc
        |d| + 1 < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := hm1
        _ = (1 / 2 : ℝ) ^ (m + 1) / (1 / 3 : ℝ) ^ m := h32.symm
        _ ≤ (cantor t - cantor a) / (1 / 3 : ℝ) ^ m :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ ≤ (cantor t - cantor a) / (t - a) :=
            div_le_div_of_nonneg_left
              (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity])
              hat_lt (by linarith)
    linarith [le_abs_self ((a - t)⁻¹ * (cantor a - cantor t) - d), le_abs_self d]

private lemma cantor_ae_differentiableAt :
    ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ cantor t :=
  cantor_monotone.ae_differentiableAt

end Cantor

section CaseGeTwo

private noncomputable def bumpQ (η u : ℝ) : ℝ :=
  if u ≤ η / 2 then 0
  else if u ≤ η then cantor ((u - η / 2) / (η / 2))
  else if u ≤ 1 - η then 1
  else if u ≤ 1 - η / 2 then cantor ((1 - η / 2 - u) / (η / 2))
  else 0

private lemma bumpQ_continuous {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    Continuous (bumpQ η) := by
  have hc4 : Continuous (fun u : ℝ =>
      if u ≤ 1 - η / 2 then cantor ((1 - η / 2 - u) / (η / 2)) else 0) := by
    refine continuous_if_le continuous_id continuous_const
      (cantor_continuous.comp ((continuous_const.sub continuous_id).div_const _)).continuousOn
      continuousOn_const (fun u hu => ?_)
    subst u
    simp [cantor_eq_zero_of_nonpos le_rfl]
  have hc3 : Continuous (fun u : ℝ =>
      if u ≤ 1 - η then 1
      else if u ≤ 1 - η / 2 then cantor ((1 - η / 2 - u) / (η / 2))
      else 0) := by
    refine continuous_if_le continuous_id continuous_const continuousOn_const
      hc4.continuousOn (fun u hu => ?_)
    subst u
    have harg : (1 - η / 2 - (1 - η)) / (η / 2) = 1 := by
      field_simp [hη0.ne']
      ring
    rw [if_pos (by linarith), harg, cantor_eq_one_of_one_le le_rfl]
  have hc2 : Continuous (fun u : ℝ =>
      if u ≤ η then cantor ((u - η / 2) / (η / 2))
      else if u ≤ 1 - η then 1
      else if u ≤ 1 - η / 2 then cantor ((1 - η / 2 - u) / (η / 2))
      else 0) := by
    refine continuous_if_le continuous_id continuous_const
      (cantor_continuous.comp ((continuous_id.sub continuous_const).div_const _)).continuousOn
      hc3.continuousOn (fun u hu => ?_)
    subst u
    have harg : (η - η / 2) / (η / 2) = 1 := by
      field_simp [hη0.ne']
      ring
    rw [if_pos (by linarith), harg, cantor_eq_one_of_one_le le_rfl]
  unfold bumpQ
  refine continuous_if_le continuous_id continuous_const continuousOn_const hc2.continuousOn
    (fun u hu => ?_)
  subst u
  rw [if_pos (by linarith)]
  simp [cantor_eq_zero_of_nonpos le_rfl]

private lemma bumpQ_nonneg {η u : ℝ} : 0 ≤ bumpQ η u := by
  unfold bumpQ
  split_ifs <;> simp [cantor_nonneg]

private lemma bumpQ_le_one {η u : ℝ} : bumpQ η u ≤ 1 := by
  unfold bumpQ
  split_ifs <;> simp [cantor_le_one]

private lemma bumpQ_eq_zero_left {η u : ℝ} (hu : u ≤ η / 2) : bumpQ η u = 0 := by
  simp [bumpQ, hu]

private lemma bumpQ_eq_zero_right {η u : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hu : 1 - η / 2 ≤ u) : bumpQ η u = 0 := by
  unfold bumpQ
  split_ifs with h1 h2 h3 h4
  · rfl
  · linarith
  · linarith
  · have : u = 1 - η / 2 := le_antisymm h4 hu
    subst this
    simp [cantor_eq_zero_of_nonpos le_rfl]
  · rfl

private lemma bumpQ_eq_one {η u : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 4)
    (hu1 : η ≤ u) (hu2 : u ≤ 1 - η) : bumpQ η u = 1 := by
  unfold bumpQ
  split_ifs with h1 h2
  · linarith
  · have : u = η := le_antisymm h2 hu1
    subst u
    have : (η - η / 2) / (η / 2) = 1 := by field_simp [hη0.ne']; ring
    rw [this, cantor_eq_one_of_one_le le_rfl]
  · rfl

private lemma bumpQ_deriv_eq_zero {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    {u d : ℝ} (hd : HasDerivAt (bumpQ η) d u) : d = 0 := by
  by_cases h1 : u < η / 2
  · have heq : ∀ᶠ s in 𝓝 u, bumpQ η s = 0 := by
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact bumpQ_eq_zero_left hs.le
    exact (hd.congr_of_eventuallyEq (Eventually.mono heq fun _ h => h.symm)).unique (hasDerivAt_const u 0)
  by_cases h2 : η / 2 < u ∧ u < η
  · have heq : ∀ᶠ s in 𝓝 u, bumpQ η s = cantor ((s - η / 2) / (η / 2)) := by
      filter_upwards [Ioo_mem_nhds h2.1 h2.2] with s hs
      unfold bumpQ
      split_ifs <;> linarith [hs.1, hs.2]
    have hcomp : HasDerivAt (fun t => bumpQ η (t * (η / 2) + η / 2)) (d * (η / 2))
        ((u - η / 2) / (η / 2)) := by
      have hlin : HasDerivAt (fun t : ℝ => t * (η / 2) + η / 2) (η / 2)
          ((u - η / 2) / (η / 2)) := by
        simpa using ((hasDerivAt_id _).mul_const (η / 2)).add_const (η / 2)
      have hu_eq : ((u - η / 2) / (η / 2)) * (η / 2) + η / 2 = u := by
        field_simp [hη0.ne']; ring
      exact HasDerivAt.comp ((u - η / 2) / (η / 2)) (hu_eq ▸ hd) hlin
    have hcantor : HasDerivAt cantor (d * (η / 2)) ((u - η / 2) / (η / 2)) := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show 0 < (u - η / 2) / (η / 2) by
        exact div_pos (by linarith [h2.1]) (by linarith))
        (show (u - η / 2) / (η / 2) < 1 by
          rw [div_lt_one (by linarith)]; linarith [h2.2])] with t ht
      have hs1 : η / 2 < t * (η / 2) + η / 2 := by nlinarith [ht.1]
      have hs2 : t * (η / 2) + η / 2 < η := by nlinarith [ht.2]
      unfold bumpQ
      split_ifs with c1 c2 c3 c4
      · linarith
      · have harg : (t * (η / 2) + η / 2 - η / 2) / (η / 2) = t := by
          field_simp [hη0.ne']
          ring
        rw [harg]
      · linarith
      · linarith
      · linarith
    have hz := cantor_deriv_eq_zero hcantor
    nlinarith
  by_cases h3 : η < u ∧ u < 1 - η
  · have heq : ∀ᶠ s in 𝓝 u, bumpQ η s = 1 := by
      filter_upwards [Ioo_mem_nhds h3.1 h3.2] with s hs
      exact bumpQ_eq_one hη0 hη1 hs.1.le hs.2.le
    exact (hd.congr_of_eventuallyEq (Eventually.mono heq fun _ h => h.symm)).unique (hasDerivAt_const u 1)
  by_cases h4 : 1 - η < u ∧ u < 1 - η / 2
  · have hcomp : HasDerivAt (fun t => bumpQ η (1 - η / 2 - t * (η / 2))) (d * (-(η / 2)))
        ((1 - η / 2 - u) / (η / 2)) := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - η / 2 - t * (η / 2)) (-(η / 2))
          ((1 - η / 2 - u) / (η / 2)) := by
        simpa [sub_eq_add_neg] using
          (((hasDerivAt_id ((1 - η / 2 - u) / (η / 2))).mul_const (η / 2)).neg).const_add
            (1 - η / 2)
      have hu_eq : 1 - η / 2 - ((1 - η / 2 - u) / (η / 2)) * (η / 2) = u := by
        field_simp [hη0.ne']; ring
      exact HasDerivAt.comp ((1 - η / 2 - u) / (η / 2)) (hu_eq ▸ hd) hlin
    have hcantor : HasDerivAt cantor (d * (-(η / 2))) ((1 - η / 2 - u) / (η / 2)) := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show 0 < (1 - η / 2 - u) / (η / 2) by
        exact div_pos (by linarith [h4.2]) (by linarith))
        (show (1 - η / 2 - u) / (η / 2) < 1 by
          rw [div_lt_one (by linarith)]; linarith [h4.1])] with t ht
      have hs1 : 1 - η < 1 - η / 2 - t * (η / 2) := by nlinarith [ht.2]
      have hs2 : 1 - η / 2 - t * (η / 2) < 1 - η / 2 := by nlinarith [ht.1]
      unfold bumpQ
      split_ifs with c1 c2 c3 c4
      · linarith
      · linarith
      · linarith
      · have harg : (1 - η / 2 - (1 - η / 2 - t * (η / 2))) / (η / 2) = t := by
          field_simp [hη0.ne']; ring
        rw [harg]
      · linarith
    have hz := cantor_deriv_eq_zero hcantor
    nlinarith
  by_cases h5 : 1 - η / 2 < u
  · have heq : ∀ᶠ s in 𝓝 u, bumpQ η s = 0 := by
      filter_upwards [Ioi_mem_nhds h5] with s hs
      exact bumpQ_eq_zero_right hη0 hη1 hs.le
    exact (hd.congr_of_eventuallyEq (Eventually.mono heq fun _ h => h.symm)).unique (hasDerivAt_const u 0)
  -- At boundary points η/2, η, 1-η, 1-η/2, one side is constant!
  have hslope := hd.tendsto_slope_zero
  push Not at h1 h2 h3 h4 h5
  by_cases hb1 : u ≤ η / 2
  · have heq : u = η / 2 := le_antisymm hb1 h1
    subst heq
    have hlt : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (η / 2 + s) - bumpQ η (η / 2)))
        (𝓝[<] 0) (𝓝 d) := hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_lt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (η / 2 + s) - bumpQ η (η / 2)))
        (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s < 0 := hs
      rw [bumpQ_eq_zero_left le_rfl, bumpQ_eq_zero_left (by linarith), sub_zero, mul_zero]
    exact tendsto_nhds_unique hlt hzero
  by_cases hb2 : u ≤ η
  · have heq : u = η := le_antisymm hb2 (h2 (lt_of_not_ge hb1))
    subst u
    have hgt : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (η + s) - bumpQ η η))
        (𝓝[>] 0) (𝓝 d) := hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_gt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (η + s) - bumpQ η η))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - 2 * η by linarith)] with s hs
      rw [bumpQ_eq_one hη0 hη1 le_rfl (by linarith),
        bumpQ_eq_one hη0 hη1 (by linarith [hs.1]) (by linarith [hs.2]), sub_self, mul_zero]
    exact tendsto_nhds_unique hgt hzero
  by_cases hb3 : u ≤ 1 - η
  · have heq : u = 1 - η := le_antisymm hb3 (h3 (lt_of_not_ge hb2))
    subst heq
    have hlt : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (1 - η + s) - bumpQ η (1 - η)))
        (𝓝[<] 0) (𝓝 d) := hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_lt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (1 - η + s) - bumpQ η (1 - η)))
        (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -(1 - 2 * η) < 0 by linarith)] with s hs
      rw [bumpQ_eq_one hη0 hη1 (by linarith) le_rfl,
        bumpQ_eq_one hη0 hη1 (by linarith [hs.1]) (by linarith [hs.2]), sub_self, mul_zero]
    exact tendsto_nhds_unique hlt hzero
  · have heq : u = 1 - η / 2 := le_antisymm h5 (h4 (lt_of_not_ge hb3))
    subst heq
    have hgt : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (1 - η / 2 + s) - bumpQ η (1 - η / 2)))
        (𝓝[>] 0) (𝓝 d) := hslope.mono_left (nhdsWithin_mono 0 (fun _ hs => ne_of_gt hs))
    have hzero : Tendsto (fun s : ℝ => s⁻¹ * (bumpQ η (1 - η / 2 + s) - bumpQ η (1 - η / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      rw [bumpQ_eq_zero_right hη0 hη1 le_rfl, bumpQ_eq_zero_right hη0 hη1 (by linarith),
        sub_self, mul_zero]
    exact tendsto_nhds_unique hgt hzero

open scoped Pointwise in
private lemma qmp_mul_left {a : ℝ} (ha : a ≠ 0) :
    Measure.QuasiMeasurePreserving (fun u : ℝ => a * u) volume volume := by
  refine ⟨measurable_const_mul a, ?_⟩
  intro s h0
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null h0
  refine measure_mono_null hst ?_
  rw [Measure.map_apply (measurable_const_mul a) htm]
  have hpre : (fun u : ℝ => a * u) ⁻¹' t = (a⁻¹) • t := by
    ext u; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha)]
  rw [hpre, Measure.addHaar_smul volume a⁻¹ t, ht0, mul_zero]

private lemma bumpQ_ae_differentiableAt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∀ᵐ u ∂(volume : Measure ℝ), DifferentiableAt ℝ (bumpQ η) u := by
  have h1 : ∀ᵐ u ∂volume, DifferentiableAt ℝ (fun u => cantor ((u - η / 2) / (η / 2))) u := by
    have hcomp : Measure.QuasiMeasurePreserving (fun u : ℝ => (u - η / 2) / (η / 2)) volume volume := by
      have hsub := (measurePreserving_sub_right (volume : Measure ℝ) (η / 2)).quasiMeasurePreserving
      have hdiv := qmp_mul_left (inv_ne_zero (by linarith : η / 2 ≠ 0))
      convert hdiv.comp hsub using 1
      ext u; simp; ring
    have hae := hcomp.ae cantor_ae_differentiableAt
    filter_upwards [hae] with u hu
    exact hu.comp u (((differentiableAt_id (𝕜 := ℝ)).sub_const _).div_const _)
  have h2 : ∀ᵐ u ∂volume, DifferentiableAt ℝ (fun u => cantor ((1 - η / 2 - u) / (η / 2))) u := by
    have hcomp : Measure.QuasiMeasurePreserving (fun u : ℝ => (1 - η / 2 - u) / (η / 2)) volume volume := by
      have hneg := ((measurePreserving_add_left (volume : Measure ℝ) (1 - η / 2)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))).quasiMeasurePreserving
      have hdiv := qmp_mul_left (inv_ne_zero (by linarith : η / 2 ≠ 0))
      convert hdiv.comp hneg using 1
      ext u; simp [Function.comp_def, sub_eq_add_neg]; ring
    have hae := hcomp.ae cantor_ae_differentiableAt
    filter_upwards [hae] with u hu
    exact hu.comp u (((differentiableAt_const (1 - η / 2)).sub (differentiableAt_id (𝕜 := ℝ))).div_const _)
  have hne_pts : ∀ᵐ u ∂(volume : Measure ℝ),
      u ≠ η / 2 ∧ u ≠ η ∧ u ≠ 1 - η ∧ u ≠ 1 - η / 2 := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_)
      ((by simp : ({η / 2, η, 1 - η, 1 - η / 2} : Set ℝ).Finite).measure_zero volume)
    simp only [Set.mem_ofPred_eq, not_and, not_not] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : u = η / 2; · exact Or.inl h1
    by_cases h2 : u = η; · exact Or.inr (Or.inl h2)
    by_cases h3 : u = 1 - η; · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (hu h1 h2 h3)))
  filter_upwards [h1, h2, hne_pts] with u hu1 hu2 ⟨hn1, hn2, hn3, hn4⟩
  rcases lt_or_gt_of_ne hn1 with ha | ha
  · exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ha) fun s hs => bumpQ_eq_zero_left hs.le)).differentiableAt
  rcases lt_or_gt_of_ne hn2 with hb | hb
  · refine hu1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ha hb] with s hs
    unfold bumpQ
    split_ifs <;> linarith [hs.1, hs.2]
  rcases lt_or_gt_of_ne hn3 with hc | hc
  · refine (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hb hc] with s hs
    exact bumpQ_eq_one hη0 hη1 hs.1.le hs.2.le
  rcases lt_or_gt_of_ne hn4 with hd | hd
  · refine hu2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc hd] with s hs
    unfold bumpQ
    split_ifs <;> linarith [hs.1, hs.2]
  · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hd] with s hs
    exact bumpQ_eq_zero_right hη0 hη1 hs.le

private noncomputable def stripH (M : ℕ) (w η t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (-M : ℤ) M,
    (if Even j then (1 : ℝ) else -1) * bumpQ η (t / w - j)

private lemma stripH_continuous (M : ℕ) {w η : ℝ} (_hw : 0 < w) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    Continuous (stripH M w η) := by
  unfold stripH
  refine continuous_finsetSum _ (fun j _ => ?_)
  exact continuous_const.mul ((bumpQ_continuous hη0 hη1).comp
    ((continuous_id.div_const w).sub continuous_const))

private lemma stripH_abs_le_one (M : ℕ) {w η : ℝ} (_hw : 0 < w) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (t : ℝ) : |stripH M w η t| ≤ 1 := by
  unfold stripH
  by_cases hex : ∃ j₀ ∈ Finset.Ico (-M : ℤ) M, bumpQ η (t / w - j₀) ≠ 0
  · obtain ⟨j₀, hj₀, hnz⟩ := hex
    have hj₀_loc : (j₀ : ℝ) + η / 2 < t / w ∧ t / w < (j₀ : ℝ) + 1 - η / 2 := by
      constructor <;> by_contra hle <;> apply hnz
      · exact bumpQ_eq_zero_left (by linarith)
      · exact bumpQ_eq_zero_right hη0 hη1 (by linarith)
    rw [Finset.sum_eq_single j₀]
    · rw [abs_mul]
      have hsign : |(if Even j₀ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hsign, one_mul, abs_of_nonneg bumpQ_nonneg]
      exact bumpQ_le_one
    · intro j hj hne
      have hzero : bumpQ η (t / w - j) = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
          exact bumpQ_eq_zero_right hη0 hη1 (by linarith [hj₀_loc.1])
        · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
          exact bumpQ_eq_zero_left (by linarith [hj₀_loc.2])
      rw [hzero, mul_zero]
    · intro hnot
      exact absurd hj₀ hnot
  · push Not at hex
    rw [Finset.sum_eq_zero (fun j hj => by rw [hex j hj, mul_zero]), abs_zero]
    exact zero_le_one

private lemma stripH_eq_single_nhds (M : ℕ) {w η : ℝ} (hw : 0 < w) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (t : ℝ) :
    (∀ᶠ s in 𝓝 t, stripH M w η s = 0) ∨
    ∃ j₀ ∈ Finset.Ico (-M : ℤ) M, ∀ᶠ s in 𝓝 t,
      stripH M w η s = (if Even j₀ then (1 : ℝ) else -1) * bumpQ η (s / w - j₀) := by
  by_cases hex : ∃ j₀ ∈ Finset.Ico (-M : ℤ) M,
      (j₀ : ℝ) + η / 4 ≤ t / w ∧ t / w ≤ (j₀ : ℝ) + 1 - η / 4
  · obtain ⟨j₀, hj₀, hlo, hhi⟩ := hex
    refine Or.inr ⟨j₀, hj₀, ?_⟩
    filter_upwards [Ioo_mem_nhds (show ((j₀ : ℝ) + η / 8) * w < t by
        rw [← lt_div_iff₀ hw]; linarith)
      (show t < ((j₀ : ℝ) + 1 - η / 8) * w by
        rw [← div_lt_iff₀ hw]; linarith)] with s hs
    have hs1 : (j₀ : ℝ) + η / 8 < s / w := (lt_div_iff₀ hw).mpr hs.1
    have hs2 : s / w < (j₀ : ℝ) + 1 - η / 8 := (div_lt_iff₀ hw).mpr hs.2
    unfold stripH
    refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun hnot => absurd hj₀ hnot)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
      rw [bumpQ_eq_zero_right hη0 hη1 (by linarith), mul_zero]
    · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      rw [bumpQ_eq_zero_left (by linarith), mul_zero]
  · push Not at hex
    refine Or.inl ?_
    have hdisj : ∀ j ∈ Finset.Ico (-M : ℤ) M,
        ∀ᶠ s in 𝓝 t, bumpQ η (s / w - j) = 0 := by
      intro j hj
      by_cases hleft : t / w < (j : ℝ) + η / 4
      · filter_upwards [Iio_mem_nhds ((div_lt_iff₀ hw).mp hleft)] with s hs
        have : s / w < (j : ℝ) + η / 4 := (div_lt_iff₀ hw).mpr hs
        exact bumpQ_eq_zero_left (by linarith)
      · push Not at hleft
        have hright := hex j hj hleft
        filter_upwards [Ioi_mem_nhds ((lt_div_iff₀ hw).mp hright)] with s hs
        have : (j : ℝ) + 1 - η / 4 < s / w := (lt_div_iff₀ hw).mpr hs
        exact bumpQ_eq_zero_right hη0 hη1 (by linarith)
    have hall := (Finset.eventually_all (Finset.Ico (-M : ℤ) M)).mpr hdisj
    filter_upwards [hall] with s hs
    unfold stripH
    exact Finset.sum_eq_zero (fun j hj => by rw [hs j hj, mul_zero])

private lemma stripH_deriv_eq_zero (M : ℕ) {w η : ℝ} (hw : 0 < w) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    {t d : ℝ} (hd : HasDerivAt (stripH M w η) d t) : d = 0 := by
  rcases stripH_eq_single_nhds M hw hη0 hη1 t with h0 | ⟨j₀, _, hj₀⟩
  · exact (hd.congr_of_eventuallyEq (Eventually.mono h0 fun _ h => h.symm)).unique (hasDerivAt_const t 0)
  · have hd' := hd.congr_of_eventuallyEq (Eventually.mono hj₀ fun _ h => h.symm)
    let c : ℝ := if Even j₀ then 1 else -1
    have hc2 : c * c = 1 := by dsimp [c]; split_ifs <;> norm_num
    have hcomp : HasDerivAt (fun u => c * bumpQ η (((u + j₀) * w) / w - j₀)) (d * w) (t / w - j₀) := by
      have hlin : HasDerivAt (fun u : ℝ => (u + j₀) * w) w (t / w - j₀) := by
        simpa using ((hasDerivAt_id (t / w - j₀)).add_const (j₀ : ℝ)).mul_const w
      have hpt : (t / w - j₀ + j₀) * w = t := by field_simp [hw.ne']; ring
      have hd'' : HasDerivAt (fun x => c * bumpQ η (x / w - j₀)) d ((t / w - j₀ + j₀) * w) := by
        rwa [hpt]
      have hcomp0 := HasDerivAt.comp (t / w - j₀) (h₂ := fun x => c * bumpQ η (x / w - j₀))
        (h := fun u => (u + j₀) * w) hd'' hlin
      exact hcomp0
    have hq : HasDerivAt (bumpQ η) (c * (d * w)) (t / w - j₀) := by
      refine (hcomp.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      have hdiv : (u + j₀) * w / w - j₀ = u := by field_simp [hw.ne']; ring
      change bumpQ η u = c * (c * bumpQ η ((u + j₀) * w / w - j₀))
      rw [hdiv, ← mul_assoc, hc2, one_mul]
    have hz := bumpQ_deriv_eq_zero hη0 hη1 hq
    have hdw : c * (c * (d * w)) = 0 := by rw [hz, mul_zero]
    rw [← mul_assoc, hc2, one_mul] at hdw
    exact (mul_eq_zero.mp hdw).resolve_right hw.ne'

private lemma stripH_ae_differentiableAt (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ (stripH M w η) t := by
  have hterm : ∀ j : ℤ, ∀ᵐ t ∂volume,
      DifferentiableAt ℝ (fun s => (if Even j then (1 : ℝ) else -1) * bumpQ η (s / w - j)) t := by
    intro j
    have hmp : Measure.QuasiMeasurePreserving (fun s : ℝ => w⁻¹ * s - j) volume volume :=
      (measurePreserving_sub_right (volume : Measure ℝ) (j : ℝ)).quasiMeasurePreserving.comp
        (qmp_mul_left (inv_ne_zero hw.ne'))
    have hae := hmp.ae (bumpQ_ae_differentiableAt hη0 hη1)
    filter_upwards [hae] with t ht
    have hdiff : DifferentiableAt ℝ (fun s => bumpQ η (s / w - j)) t := by
      refine (ht.comp t (((differentiableAt_id.const_mul w⁻¹).sub_const (j : ℝ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [div_eq_inv_mul])
    exact hdiff.const_mul _
  have hall : ∀ᵐ t ∂volume, ∀ j ∈ Finset.Ico (-M : ℤ) M,
      DifferentiableAt ℝ (fun s => (if Even j then (1 : ℝ) else -1) * bumpQ η (s / w - j)) t :=
    (ae_ball_iff (Finset.Ico (-M : ℤ) M).countable_toSet).mpr (fun j _ => hterm j)
  filter_upwards [hall] with t ht
  exact DifferentiableAt.fun_sum ht

private lemma stripH_eq_const_on_Ioo (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) {j₀ : ℤ} (hj₀ : j₀ ∈ Finset.Ico (-M : ℤ) M)
    {t : ℝ} (ht1 : (j₀ : ℝ) * w + η * w ≤ t) (ht2 : t ≤ (j₀ + 1 : ℝ) * w - η * w) :
    stripH M w η t = if Even j₀ then 1 else -1 := by
  unfold stripH
  rw [Finset.sum_eq_single j₀]
  · have hq : bumpQ η (t / w - j₀) = 1 := by
      refine bumpQ_eq_one hη0 hη1 ?_ ?_
      · rw [le_sub_iff_add_le, le_div_iff₀ hw]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hw]; linarith
    rw [hq, mul_one]
  · intro j _ hne
    have hq : bumpQ η (t / w - j) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
        refine bumpQ_eq_zero_right hη0 hη1 ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hw]
        nlinarith
      · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        refine bumpQ_eq_zero_left ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hw]
        nlinarith
    rw [hq, mul_zero]
  · intro hnot
    exact absurd hj₀ hnot

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toContinuousLinearMap

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i := rfl

private lemma norm_coordCLM_le_one {n : ℕ} (i : Fin n) : ‖coordCLM i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul, coordCLM_apply]
  exact PiLp.norm_apply_le x i

private noncomputable def basisE {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)

private lemma norm_basisE {n : ℕ} (i : Fin n) : ‖basisE i‖ = 1 := by
  simp [basisE]

private lemma basisE_apply_same {n : ℕ} (i : Fin n) : basisE i i = 1 := by
  simp [basisE]

private lemma basisE_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : basisE i j = 0 := by
  simp [basisE, h]

private lemma stripFunc_hasFDerivAt_zero {m : ℕ} (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : EuclideanSpace ℝ (Fin (m + 2))) (hx1 : x 1 = 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 2)) => y 1 * stripH M w η (y 0))
      (stripH M w η (x 0) • coordCLM 1) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr (fun ε hε => ?_)
  have hcont : ContinuousAt (stripH M w η) (x 0) :=
    (stripH_continuous M hw hη0 hη1).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (m + 2))) hδ] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv0 : dist (x 0 + v 0) (x 0) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt (PiLp.norm_apply_le v 0) hv
  have hdiff : |stripH M w η (x 0 + v 0) - stripH M w η (x 0)| < ε := by
    simpa [Real.dist_eq] using hδ_ball hv0
  have heq : (x + v) 1 * stripH M w η ((x + v) 0) - x 1 * stripH M w η (x 0) -
      (stripH M w η (x 0) • coordCLM 1) v =
      v 1 * (stripH M w η (x 0 + v 0) - stripH M w η (x 0)) := by
    simp only [PiLp.add_apply, hx1, zero_mul, sub_zero, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, coordCLM_apply]
    ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  calc
    |v 1| * |stripH M w η (x 0 + v 0) - stripH M w η (x 0)|
      ≤ ‖v‖ * ε := by
        refine mul_le_mul (PiLp.norm_apply_le v 1) hdiff.le (abs_nonneg _) (norm_nonneg _)
    _ = ε * ‖v‖ := mul_comm _ _

private lemma fin_one_ne_zero (m : ℕ) : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv

private lemma stripFunc_hasFDerivAt_of_diff {m : ℕ} (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : EuclideanSpace ℝ (Fin (m + 2)))
    (hd : DifferentiableAt ℝ (stripH M w η) (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 2)) => y 1 * stripH M w η (y 0))
      (stripH M w η (x 0) • coordCLM 1) x := by
  have hdz : HasDerivAt (stripH M w η) 0 (x 0) := by
    rw [← stripH_deriv_eq_zero M hw hη0 hη1 hd.hasDerivAt]
    exact hd.hasDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 2)) => coordCLM (n := m + 2) 1 y)
      (coordCLM 1) x := (coordCLM (n := m + 2) 1).hasFDerivAt
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 2)) => stripH M w η (coordCLM (n := m + 2) 0 y))
      ((0 : ℝ →L[ℝ] ℝ).comp (coordCLM (n := m + 2) 0)) x := by
    change HasFDerivAt (stripH M w η ∘ coordCLM (n := m + 2) 0) _ x
    exact (hdz.hasFDerivAt.congr_fderiv (by ext; simp)).comp x (coordCLM (n := m + 2) 0).hasFDerivAt
  have hmul := h1.mul h2
  have hfeq : coordCLM 1 x • ((0 : ℝ →L[ℝ] ℝ).comp (coordCLM (n := m + 2) 0)) +
      stripH M w η (coordCLM 0 x) • coordCLM 1 = stripH M w η (x 0) • coordCLM 1 := by
    ext v; simp [coordCLM_apply]
  rw [← hfeq]
  exact hmul

private lemma stripFunc_differentiableAt_iff {m : ℕ} (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (x : EuclideanSpace ℝ (Fin (m + 2)))
    (hdf : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (m + 2)) => y 1 * stripH M w η (y 0)) x) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 2)) => y 1 * stripH M w η (y 0))
      (stripH M w η (x 0) • coordCLM 1) x := by
  by_cases hx1 : x 1 = 0
  · exact stripFunc_hasFDerivAt_zero M hw hη0 hη1 x hx1
  · have hline : DifferentiableAt ℝ
        (fun t : ℝ => coordCLM 1 (x + (t - x 0) • basisE 0) *
          stripH M w η (coordCLM 0 (x + (t - x 0) • basisE 0)))
        (x 0) := by
      have hx_eq : x + (x 0 - x 0) • basisE 0 = x := by simp
      have hdf' : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin (m + 2)) => y 1 * stripH M w η (y 0))
          (x + (x 0 - x 0) • basisE 0) := hx_eq.symm ▸ hdf
      exact hdf'.comp (x 0) ((differentiableAt_const x).add
        ((differentiableAt_id.sub_const (x 0)).smul_const (basisE 0)))
    have hline_eq : (fun t : ℝ => coordCLM 1 (x + (t - x 0) • basisE 0) *
        stripH M w η (coordCLM 0 (x + (t - x 0) • basisE 0))) =
        (fun t : ℝ => x 1 * stripH M w η t) := by
      ext t
      simp [coordCLM_apply, PiLp.add_apply, PiLp.smul_apply, basisE_apply_same,
        basisE_apply_ne (fin_one_ne_zero m)]
    rw [hline_eq] at hline
    have hdh : DifferentiableAt ℝ (stripH M w η) (x 0) := by
      simpa [hx1] using hline.const_mul (x 1)⁻¹
    exact stripFunc_hasFDerivAt_of_diff M hw hη0 hη1 x hdh

private noncomputable def splitE2MeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 2)) ≃ᵐ ℝ × (ℝ × (Fin m → ℝ)) :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0)).trans
    (MeasurableEquiv.refl ℝ |>.prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0))

private lemma volume_preserving_splitE2 (m : ℕ) :
    MeasurePreserving (splitE2MeasEquiv m)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin (m + 2))).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  exact ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)

private lemma splitE2_symm_apply {m : ℕ} (t y : ℝ) (z : Fin m → ℝ) :
    (splitE2MeasEquiv m).symm (t, y, z) =
      WithLp.toLp 2 (Fin.cons t (Fin.cons y z)) := by
  ext i
  refine Fin.cases rfl (Fin.cases rfl (fun k => rfl)) i

private lemma splitE2_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 2))) :
    splitE2MeasEquiv m x = (x 0, x 1, fun k : Fin m => x k.succ.succ) := rfl

private lemma splitE2_symm_step0 {m : ℕ} (t₁ t₂ y : ℝ) (z : Fin m → ℝ) :
    (splitE2MeasEquiv m).symm (t₂, y, z) =
      (splitE2MeasEquiv m).symm (t₁, y, z) + (t₂ - t₁) • basisE 0 := by
  ext i
  rw [splitE2_symm_apply]
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i
  · simp [splitE2_symm_apply, basisE_apply_same]
  · simp [splitE2_symm_apply, basisE_apply_ne (fin_one_ne_zero m)]
  · simp [splitE2_symm_apply, basisE_apply_ne (Fin.succ_ne_zero k.succ)]

private lemma splitE2_symm_step1 {m : ℕ} (t y₁ y₂ : ℝ) (z : Fin m → ℝ) :
    (splitE2MeasEquiv m).symm (t, y₂, z) =
      (splitE2MeasEquiv m).symm (t, y₁, z) + (y₂ - y₁) • basisE 1 := by
  ext i
  rw [splitE2_symm_apply]
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i
  · simp [splitE2_symm_apply, basisE_apply_ne (fin_one_ne_zero m).symm]
  · simp [splitE2_symm_apply, basisE_apply_same]
  · simp [splitE2_symm_apply, basisE_apply_ne (Fin.ne_of_val_ne (i := k.succ.succ) (j := (1 : Fin (m + 2))) (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))]

private lemma ftc_strip_pair_bound {m : ℕ} (M : ℕ) {w η : ℝ} (hw : 0 < w)
    (hη0 : 0 < η) (hη1 : η < 1 / 4)
    {j : ℤ} (hj_even : Even j)
    (hj0 : j ∈ Finset.Ico (-M : ℤ) M) (hj1 : j + 1 ∈ Finset.Ico (-M : ℤ) M)
    {a b Δ : ℝ} (hΔ0 : 0 < Δ) (hΔb : 2 * Δ < b - a)
    {z : Fin m → ℝ}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 1))
    (hsub : ∀ t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∀ y ∈ Icc a b,
      (splitE2MeasEquiv m).symm (t, y, z) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    let f : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := fun x => x 1 * stripH M w η (x 0)
    let F : ℝ × ℝ → ℝ := fun p =>
      ‖fderiv ℝ f ((splitE2MeasEquiv m).symm (p.1, p.2, z)) -
        fderiv ℝ g ((splitE2MeasEquiv m).symm (p.1, p.2, z))‖
    2 * (1 - 2 * η) * w * (b - a - Δ) ≤
      (1 + w / Δ) *
        ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y) := by
  intro f F
  let pt : ℝ × ℝ → EuclideanSpace ℝ (Fin (m + 2)) := fun p =>
    (splitE2MeasEquiv m).symm (p.1, p.2, z)
  have hpt_eq : ∀ t y, pt (t, y) = pt (0, 0) + t • basisE 0 + y • basisE 1 := by
    intro t y
    dsimp [pt]
    rw [splitE2_symm_step1 (t := t) (y₁ := 0) (y₂ := y) z,
      splitE2_symm_step0 (t₁ := 0) (t₂ := t) (y := 0) z]
    simp [add_assoc]
  have hpt_cont : Continuous pt := by
    have heq : pt = fun p => pt (0, 0) + p.1 • basisE 0 + p.2 • basisE 1 :=
      funext fun p => hpt_eq p.1 p.2
    rw [heq]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  let R : Set (ℝ × ℝ) := Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) ×ˢ Icc a b
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn (fun p => fderiv ℝ g (pt p)) R := by
    have hcd1 : ContinuousOn (fderiv ℝ g) (Metric.ball 0 1) :=
      hg_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    exact hcd1.comp hpt_cont.continuousOn (fun p hp => hsub p.1 hp.1 p.2 hp.2)
  obtain ⟨Mg, hMg⟩ := hR_comp.exists_bound_of_continuousOn hg_cont
  have hF_meas : Measurable F := by
    have hf_meas : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
    have hg_meas : Measurable (fderiv ℝ g) := measurable_fderiv ℝ g
    exact ((hf_meas.sub hg_meas).comp hpt_cont.measurable).norm
  have hF_bound : ∀ p ∈ R, ‖F p‖ ≤ 1 + Mg := by
    intro p hp
    have hfx : ‖fderiv ℝ f (pt p)‖ ≤ 1 := by
      by_cases hdf : DifferentiableAt ℝ f (pt p)
      · have hhas := stripFunc_differentiableAt_iff M hw hη0 hη1 (pt p) hdf
        rw [hhas.fderiv]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        have habs : |stripH M w η (pt p 0)| ≤ 1 := stripH_abs_le_one M hw hη0 hη1 _
        rw [Real.norm_eq_abs]
        exact mul_le_one₀ habs (norm_nonneg _) (norm_coordCLM_le_one 1)
      · simp [fderiv_zero_of_not_differentiableAt hdf]
    have hnorm : ‖F p‖ = ‖fderiv ℝ f (pt p) - fderiv ℝ g (pt p)‖ := norm_norm _
    rw [hnorm]
    exact (norm_sub_le _ _).trans (add_le_add hfx (hMg p hp))
  have hF_int : IntegrableOn F R volume :=
    (integrableOn_const (C := 1 + Mg) (hs := hR_comp.measure_lt_top.ne)).mono'
      hF_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem (isClosed_Icc.prod isClosed_Icc).measurableSet hF_bound)
  have hF_row_Icc : ∀ t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w),
      IntegrableOn (fun y => F (t, y)) (Icc a b) volume := fun t ht =>
    (integrableOn_const (C := 1 + Mg) (hs := measure_Icc_lt_top.ne)).mono'
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => hF_bound (t, y) ⟨ht, hy⟩))
  have hF_row : ∀ t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w),
      IntervalIntegrable (fun y => F (t, y)) volume a b := fun t ht =>
    ((uIcc_of_le (by linarith : a ≤ b)) ▸ hF_row_Icc t ht).intervalIntegrable
  have hF_col_Icc : ∀ y ∈ Icc a b,
      IntegrableOn (fun t => F (t, y)) (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w)) volume := fun y hy =>
    (integrableOn_const (C := 1 + Mg) (hs := measure_Icc_lt_top.ne)).mono'
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => hF_bound (t, y) ⟨ht, hy⟩))
  have hF_col : ∀ y ∈ Icc a b,
      IntervalIntegrable (fun t => F (t, y)) volume ((j : ℝ) * w) (((j : ℝ) + 2) * w) :=
    fun y hy => ((uIcc_of_le (by linarith : (j : ℝ) * w ≤ ((j : ℝ) + 2) * w)) ▸ hF_col_Icc y hy).intervalIntegrable
  let S₀ : Set ℝ := Ioo ((j : ℝ) * w + η * w) (((j : ℝ) + 1) * w - η * w)
  have hpt_deriv0 : ∀ t y, pt (t, y) ∈ Metric.ball 0 1 →
      HasDerivAt (fun s => g (pt (s, y))) (fderiv ℝ g (pt (t, y)) (basisE 0)) t := by
    intro t y hball
    have hdg : DifferentiableAt ℝ g (pt (t, y)) :=
      (hg_cd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hball)
    have hline : HasDerivAt (fun s => pt (s, y)) (basisE 0) t := by
      have heq : (fun s => pt (s, y)) = fun s => pt (0, 0) + s • basisE 0 + y • basisE 1 :=
        funext fun s => hpt_eq s y
      rw [heq]
      simpa using (((hasDerivAt_const t (pt (0, 0))).add
        ((hasDerivAt_id t).smul_const (basisE 0))).add_const (y • basisE 1))
    exact hdg.hasFDerivAt.comp_hasDerivAt t hline
  have hpt_deriv1 : ∀ t y, pt (t, y) ∈ Metric.ball 0 1 →
      HasDerivAt (fun s => g (pt (t, s))) (fderiv ℝ g (pt (t, y)) (basisE 1)) y := by
    intro t y hball
    have hdg : DifferentiableAt ℝ g (pt (t, y)) :=
      (hg_cd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hball)
    have hline : HasDerivAt (fun s => pt (t, s)) (basisE 1) y := by
      have heq : (fun s => pt (t, s)) = fun s => pt (0, 0) + t • basisE 0 + s • basisE 1 :=
        funext fun s => hpt_eq t s
      rw [heq]
      simpa using ((hasDerivAt_id y).smul_const (basisE 1)).const_add (pt (0, 0) + t • basisE 0)
    exact hdg.hasFDerivAt.comp_hasDerivAt y hline
  have hf_e0 : ∀ p : ℝ × ℝ, fderiv ℝ f (pt p) (basisE 0) = 0 := by
    intro p
    by_cases hdf : DifferentiableAt ℝ f (pt p)
    · have hhas := stripFunc_differentiableAt_iff M hw hη0 hη1 (pt p) hdf
      rw [hhas.fderiv]
      simp [coordCLM_apply, basisE_apply_ne (fin_one_ne_zero m)]
    · simp [fderiv_zero_of_not_differentiableAt hdf]
  have hnot_even : ¬ Even (j + 1) := by
    rcases hj_even with ⟨k, hk⟩
    intro ⟨l, hl⟩
    omega
  have hf_e1_pos : ∀ x₀ ∈ S₀, ∀ y, fderiv ℝ f (pt (x₀, y)) (basisE 1) = 1 := by
    intro x₀ hx₀ y
    have hx₀_ev : ∀ᶠ s in 𝓝 x₀, stripH M w η s = 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀] with s hs
      rw [stripH_eq_const_on_Ioo M hw hη0 hη1 hj0 hs.1.le hs.2.le, if_pos hj_even]
    have hdh : DifferentiableAt ℝ (stripH M w η) x₀ :=
      ((hasDerivAt_const x₀ (1 : ℝ)).congr_of_eventuallyEq hx₀_ev).differentiableAt
    have hpt0 : pt (x₀, y) 0 = x₀ := rfl
    have hhas := stripFunc_hasFDerivAt_of_diff M hw hη0 hη1 (pt (x₀, y)) (hpt0.symm ▸ hdh)
    rw [hhas.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordCLM_apply,
      basisE_apply_same, hpt0, Filter.Eventually.self_of_nhds hx₀_ev, mul_one]
  have hf_e1_neg : ∀ x₀ ∈ S₀, ∀ y, fderiv ℝ f (pt (x₀ + w, y)) (basisE 1) = -1 := by
    intro x₀ hx₀ y
    have hx₀_ev : ∀ᶠ s in 𝓝 (x₀ + w), stripH M w η s = -1 := by
      have hmem : x₀ + w ∈ Ioo ((j + 1 : ℤ) * w + η * w) (((j + 1 : ℤ) + 1) * w - η * w) := by
        push_cast; constructor <;> linarith [hx₀.1, hx₀.2]
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      rw [stripH_eq_const_on_Ioo M hw hη0 hη1 hj1 hs.1.le hs.2.le, if_neg hnot_even]
    have hdh : DifferentiableAt ℝ (stripH M w η) (x₀ + w) :=
      ((hasDerivAt_const (x₀ + w) (-1 : ℝ)).congr_of_eventuallyEq hx₀_ev).differentiableAt
    have hpt0 : pt (x₀ + w, y) 0 = x₀ + w := rfl
    have hhas := stripFunc_hasFDerivAt_of_diff M hw hη0 hη1 (pt (x₀ + w, y)) (hpt0.symm ▸ hdh)
    rw [hhas.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordCLM_apply,
      basisE_apply_same, hpt0, Filter.Eventually.self_of_nhds hx₀_ev, mul_one]
  have hpointwise : ∀ x₀ ∈ S₀, ∀ y₁ ∈ Icc a (a + Δ),
      2 * (b - a - Δ) ≤
        (∫ y in Icc a b, F (x₀, y)) + (∫ y in Icc a b, F (x₀ + w, y)) +
        (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁ + (b - a - Δ))) +
        (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁)) := by
    intro x₀ hx₀ y₁ hy₁
    let y₂ : ℝ := y₁ + (b - a - Δ)
    have hy₂_mem : y₂ ∈ Icc (b - Δ) b := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hy12 : y₁ ≤ y₂ := by dsimp [y₂]; linarith
    have hx0_in : x₀ ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) :=
      ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
    have hx0w_in : x₀ + w ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) :=
      ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
    have hftc_v1 : g (pt (x₀, y₂)) - g (pt (x₀, y₁)) =
        ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀, y)) (basisE 1) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => g (pt (x₀, y))) (f' := fun y => fderiv ℝ g (pt (x₀, y)) (basisE 1)) (fun y hy => ?_) ?_
      · have hyab : y ∈ Icc a b := by
          rw [uIcc_of_le hy12] at hy
          exact ⟨by linarith [hy₁.1, hy.1], by linarith [hy₂_mem.2, hy.2]⟩
        exact hpt_deriv1 x₀ y (hsub x₀ hx0_in y hyab)
      · refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun y => fderiv ℝ g (pt (x₀, y)) (basisE 1)) (Icc a b) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hx0_in, hy⟩)
        exact hcont.mono (by rw [uIcc_of_le hy12]; exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
    have hftc_v2 : g (pt (x₀ + w, y₂)) - g (pt (x₀ + w, y₁)) =
        ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀ + w, y)) (basisE 1) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => g (pt (x₀ + w, y))) (f' := fun y => fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) (fun y hy => ?_) ?_
      · have hyab : y ∈ Icc a b := by
          rw [uIcc_of_le hy12] at hy
          exact ⟨by linarith [hy₁.1, hy.1], by linarith [hy₂_mem.2, hy.2]⟩
        exact hpt_deriv1 (x₀ + w) y (hsub (x₀ + w) hx0w_in y hyab)
      · refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun y => fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) (Icc a b) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hx0w_in, hy⟩)
        exact hcont.mono (by rw [uIcc_of_le hy12]; exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
    have hftc_h1 : g (pt (x₀ + w, y₁)) - g (pt (x₀, y₁)) =
        ∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₁)) (basisE 0) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (pt (t, y₁))) (f' := fun t => fderiv ℝ g (pt (t, y₁)) (basisE 0)) (fun t ht => ?_) ?_
      · have htab : t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) := by
          rw [uIcc_of_le (by linarith)] at ht
          exact ⟨by linarith [hx0_in.1, ht.1], by linarith [hx0w_in.2, ht.2]⟩
        exact hpt_deriv0 t y₁ (hsub t htab y₁ ⟨hy₁.1, by linarith [hy₁.2]⟩)
      · refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun t => fderiv ℝ g (pt (t, y₁)) (basisE 0))
            (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w)) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, ⟨hy₁.1, by linarith [hy₁.2]⟩⟩)
        exact hcont.mono (by
          rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hx0_in.1 hx0w_in.2)
    have hftc_h2 : g (pt (x₀ + w, y₂)) - g (pt (x₀, y₂)) =
        ∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₂)) (basisE 0) := by
      symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (pt (t, y₂))) (f' := fun t => fderiv ℝ g (pt (t, y₂)) (basisE 0)) (fun t ht => ?_) ?_
      · have htab : t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) := by
          rw [uIcc_of_le (by linarith)] at ht
          exact ⟨by linarith [hx0_in.1, ht.1], by linarith [hx0w_in.2, ht.2]⟩
        exact hpt_deriv0 t y₂ (hsub t htab y₂ ⟨by linarith [hy₂_mem.1], hy₂_mem.2⟩)
      · refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun t => fderiv ℝ g (pt (t, y₂)) (basisE 0))
            (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w)) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, ⟨by linarith [hy₂_mem.1], hy₂_mem.2⟩⟩)
        exact hcont.mono (by
          rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hx0_in.1 hx0w_in.2)
    have hloop : (∫ y in y₁..y₂, fderiv ℝ g (pt (x₀, y)) (basisE 1)) -
        (∫ y in y₁..y₂, fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) =
        (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₁)) (basisE 0)) -
        (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₂)) (basisE 0)) := by
      rw [← hftc_v1, ← hftc_v2, ← hftc_h1, ← hftc_h2]
      ring
    have hsum_id : 2 * (b - a - Δ) =
        ((∫ y in y₁..y₂, (1 : ℝ)) - ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀, y)) (basisE 1)) +
        ((∫ y in y₁..y₂, (1 : ℝ)) + ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) +
        (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₁)) (basisE 0)) -
        (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₂)) (basisE 0)) := by
      have hc : ∫ _ in y₁..y₂, (1 : ℝ) = b - a - Δ := by
        simp [y₂]
      rw [hc]
      linarith [hloop]
    have hbnd_v1 : |(∫ y in y₁..y₂, (1 : ℝ)) - ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀, y)) (basisE 1)| ≤
        ∫ y in Icc a b, F (x₀, y) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume y₁ y₂ := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun y => fderiv ℝ g (pt (x₀, y)) (basisE 1)) volume y₁ y₂ := by
        refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun y => fderiv ℝ g (pt (x₀, y)) (basisE 1)) (Icc a b) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hx0_in, hy⟩)
        exact hcont.mono (by rw [uIcc_of_le hy12]; exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc
        |∫ y in y₁..y₂, (1 - fderiv ℝ g (pt (x₀, y)) (basisE 1))|
          ≤ ∫ y in y₁..y₂, |1 - fderiv ℝ g (pt (x₀, y)) (basisE 1)| :=
            intervalIntegral.abs_integral_le_integral_abs hy12
        _ ≤ ∫ y in y₁..y₂, F (x₀, y) := by
            refine intervalIntegral.integral_mono_on hy12 ?_ ?_ (fun y _ => ?_)
            · exact (hi1.sub hi2).abs
            · exact (hF_row x₀ hx0_in).mono_set (by
                rw [uIcc_of_le (by linarith : a ≤ b), uIcc_of_le hy12]
                exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
            · rw [← hf_e1_pos x₀ hx₀ y, ← sub_apply]
              simpa [F, norm_basisE] using
                (fderiv ℝ f (pt (x₀, y)) - fderiv ℝ g (pt (x₀, y))).le_opNorm (basisE 1)
        _ = ∫ y in Ioc y₁ y₂, F (x₀, y) := intervalIntegral.integral_of_le hy12
        _ ≤ ∫ y in Icc a b, F (x₀, y) := by
            refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => norm_nonneg _)
              (LE.le.eventuallyLE (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc hy₁.1 hy₂_mem.2)))
            exact hF_row_Icc x₀ hx0_in
    have hbnd_v2 : |(∫ y in y₁..y₂, (1 : ℝ)) + ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)| ≤
        ∫ y in Icc a b, F (x₀ + w, y) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume y₁ y₂ := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun y => fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) volume y₁ y₂ := by
        refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun y => fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) (Icc a b) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hx0w_in, hy⟩)
        exact hcont.mono (by rw [uIcc_of_le hy12]; exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
      rw [← intervalIntegral.integral_add hi1 hi2]
      calc
        |∫ y in y₁..y₂, (1 + fderiv ℝ g (pt (x₀ + w, y)) (basisE 1))|
          ≤ ∫ y in y₁..y₂, |1 + fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)| :=
            intervalIntegral.abs_integral_le_integral_abs hy12
        _ ≤ ∫ y in y₁..y₂, F (x₀ + w, y) := by
            refine intervalIntegral.integral_mono_on hy12 (hi1.add hi2).abs ?_ (fun y _ => ?_)
            · exact (hF_row (x₀ + w) hx0w_in).mono_set (by
                rw [uIcc_of_le (by linarith : a ≤ b), uIcc_of_le hy12]
                exact Icc_subset_Icc hy₁.1 hy₂_mem.2)
            · have heq : 1 + fderiv ℝ g (pt (x₀ + w, y)) (basisE 1) =
                  -(fderiv ℝ f (pt (x₀ + w, y)) (basisE 1) -
                    fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)) := by
                rw [hf_e1_neg x₀ hx₀ y]; ring
              rw [heq, abs_neg, ← sub_apply]
              simpa [F, norm_basisE] using
                (fderiv ℝ f (pt (x₀ + w, y)) - fderiv ℝ g (pt (x₀ + w, y))).le_opNorm (basisE 1)
        _ = ∫ y in Ioc y₁ y₂, F (x₀ + w, y) := intervalIntegral.integral_of_le hy12
        _ ≤ ∫ y in Icc a b, F (x₀ + w, y) := by
            refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => norm_nonneg _)
              (LE.le.eventuallyLE (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc hy₁.1 hy₂_mem.2)))
            exact hF_row_Icc (x₀ + w) hx0w_in
    have hbnd_h : ∀ y ∈ Icc a b,
        |∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y)) (basisE 0)| ≤
          ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y) := by
      intro y hy
      have hi : IntervalIntegrable (fun t => fderiv ℝ g (pt (t, y)) (basisE 0)) volume x₀ (x₀ + w) := by
        refine ContinuousOn.intervalIntegrable ?_
        have hcont : ContinuousOn (fun t => fderiv ℝ g (pt (t, y)) (basisE 0))
            (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w)) := by
          refine ContinuousOn.clm_apply ?_ continuousOn_const
          exact hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, hy⟩)
        exact hcont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hx0_in.1 hx0w_in.2)
      calc
        |∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y)) (basisE 0)|
          ≤ ∫ t in x₀..(x₀ + w), |fderiv ℝ g (pt (t, y)) (basisE 0)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ t in x₀..(x₀ + w), F (t, y) := by
            refine intervalIntegral.integral_mono_on (by linarith) hi.abs ?_ (fun t _ => ?_)
            · exact (hF_col y hy).mono_set (by
                rw [uIcc_of_le (by linarith : (j : ℝ) * w ≤ ((j : ℝ) + 2) * w),
                  uIcc_of_le (by linarith : x₀ ≤ x₀ + w)]
                exact Icc_subset_Icc hx0_in.1 hx0w_in.2)
            · have heq : fderiv ℝ g (pt (t, y)) (basisE 0) =
                  -(fderiv ℝ f (pt (t, y)) (basisE 0) - fderiv ℝ g (pt (t, y)) (basisE 0)) := by
                rw [hf_e0 (t, y)]; ring
              rw [heq, abs_neg, ← sub_apply]
              simpa [F, norm_basisE] using
                (fderiv ℝ f (pt (t, y)) - fderiv ℝ g (pt (t, y))).le_opNorm (basisE 0)
        _ = ∫ t in Ioc x₀ (x₀ + w), F (t, y) := intervalIntegral.integral_of_le (by linarith)
        _ ≤ ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y) := by
            refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => norm_nonneg _)
              (LE.le.eventuallyLE (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc hx0_in.1 hx0w_in.2)))
            exact hF_col_Icc y hy
    have hb1 := hbnd_h y₁ ⟨hy₁.1, by linarith [hy₁.2]⟩
    have hb2 := hbnd_h y₂ ⟨by linarith [hy₂_mem.1], hy₂_mem.2⟩
    linarith [le_abs_self ((∫ y in y₁..y₂, (1 : ℝ)) - ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀, y)) (basisE 1)),
      le_abs_self ((∫ y in y₁..y₂, (1 : ℝ)) + ∫ y in y₁..y₂, fderiv ℝ g (pt (x₀ + w, y)) (basisE 1)),
      le_abs_self (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₁)) (basisE 0)),
      neg_le_abs (∫ t in x₀..(x₀ + w), fderiv ℝ g (pt (t, y₂)) (basisE 0))]
  -- Integrate hpointwise over x₀ ∈ S₀ and y₁ ∈ Icc a (a + Δ)!
  have hF_int_prod : Integrable F
      ((volume.restrict (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w))).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hF_int
  have hI_row : IntegrableOn (fun t => ∫ y in Icc a b, F (t, y))
      (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w)) volume :=
    hF_int_prod.integral_prod_left
  have hI_col : IntegrableOn (fun y => ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y))
      (Icc a b) volume :=
    hF_int_prod.integral_prod_right
  have hS0_sub : S₀ ⊆ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) := fun x₀ hx₀ =>
    ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
  have hS0_shift_sub : (fun x₀ => x₀ + w) '' S₀ ⊆ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w) := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    exact ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
  have hS0_disj : Disjoint S₀ ((fun x₀ => x₀ + w) '' S₀) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨x', hx', rfl⟩
    linarith [hx.2, hx'.1, mul_pos hη0 hw]
  have hS0_meas : (volume.real S₀) = (1 - 2 * η) * w := by
    simp only [S₀, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by nlinarith : 0 ≤
      (((j : ℝ) + 1) * w - η * w) - ((j : ℝ) * w + η * w))]
    ring
  have hstep1 : ∀ y₁ ∈ Icc a (a + Δ),
      2 * (1 - 2 * η) * w * (b - a - Δ) ≤
        (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) +
        w * ((∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁ + (b - a - Δ))) +
          (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁))) := by
    intro y₁ hy₁
    have hL : ∫ _ in S₀, (2 * (b - a - Δ)) = 2 * (1 - 2 * η) * w * (b - a - Δ) := by
      rw [setIntegral_const, smul_eq_mul, hS0_meas]
      ring
    let G : ℝ → ℝ := fun t => ∫ y in Icc a b, F (t, y)
    have hG_int0 : IntegrableOn G S₀ volume := hI_row.mono_set hS0_sub
    have hG_int1 : IntegrableOn (fun x₀ => G (x₀ + w)) S₀ volume := by
      have hmp : MeasurePreserving (fun x₀ : ℝ => x₀ + w) volume volume :=
        measurePreserving_add_right volume w
      have hsub1 : IntegrableOn G ((fun x₀ => x₀ + w) '' S₀) volume :=
        hI_row.mono_set hS0_shift_sub
      have hpre_eq : (fun x₀ : ℝ => x₀ + w) ⁻¹' ((fun x₀ : ℝ => x₀ + w) '' S₀) = S₀ :=
        Set.preimage_image_eq _ (add_left_injective w)
      have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.addRight w).measurableEmbedding).mpr hsub1
      rwa [hpre_eq] at hcomp
    have hG_sum : (∫ x₀ in S₀, G x₀) + (∫ x₀ in S₀, G (x₀ + w)) ≤
        ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), G t := by
      have himg : ∫ x₀ in S₀, G (x₀ + w) = ∫ u in (fun x₀ => x₀ + w) '' S₀, G u := by
        dsimp only [S₀]
        rw [integral_image_eq_integral_abs_deriv_smul (f' := fun _ => (1 : ℝ)) measurableSet_Ioo]
        · simp
        · exact fun x _ => (hasDerivAt_id x).add_const w |>.hasDerivWithinAt
        · exact (add_left_injective w).injOn
      rw [himg, ← setIntegral_union hS0_disj
        ((Homeomorph.addRight w).measurableEmbedding.measurableSet_image.mpr isOpen_Ioo.measurableSet)
        hG_int0 (hI_row.mono_set hS0_shift_sub)]
      exact setIntegral_mono_set hI_row (ae_of_all _ fun t =>
        integral_nonneg (fun _ => norm_nonneg _))
        (LE.le.eventuallyLE (Set.union_subset hS0_sub hS0_shift_sub))
    let C₁ : ℝ := (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁ + (b - a - Δ))) +
      (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y₁))
    have hS0_fin : volume S₀ ≠ ⊤ := measure_Ioo_lt_top.ne
    have hR1 : ∫ x₀ in S₀, ((G x₀ + G (x₀ + w)) + C₁) =
        ((∫ x₀ in S₀, G x₀) + (∫ x₀ in S₀, G (x₀ + w))) + volume.real S₀ * C₁ := by
      rw [integral_add (f := fun x₀ => G x₀ + G (x₀ + w)) (g := fun _ => C₁)
        (hG_int0.add hG_int1) (integrableOn_const hS0_fin),
        setIntegral_const, smul_eq_mul,
        integral_add (f := G) (g := fun x₀ => G (x₀ + w)) hG_int0 hG_int1]
    have hmono := setIntegral_mono_on (integrableOn_const (C := 2 * (b - a - Δ)) hS0_fin)
      ((hG_int0.add hG_int1).add (integrableOn_const (C := C₁) hS0_fin))
      measurableSet_Ioo (fun x₀ hx₀ => by
        have := hpointwise x₀ hx₀ y₁ hy₁
        change 2 * (b - a - Δ) ≤ (G x₀ + G (x₀ + w)) + C₁
        dsimp [G, C₁]
        linarith)
    rw [hL] at hmono
    change 2 * (1 - 2 * η) * w * (b - a - Δ) ≤ ∫ x₀ in S₀, ((G x₀ + G (x₀ + w)) + C₁) at hmono
    rw [hR1, hS0_meas] at hmono
    have hC_nonneg : 0 ≤ C₁ := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
    have hCw : (1 - 2 * η) * w * C₁ ≤ w * C₁ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hC_nonneg
    linarith [hmono, hG_sum, hCw]
  -- Integrate hstep1 over y₁ ∈ Icc a (a + Δ)!
  let H₀ : ℝ → ℝ := fun y => ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), F (t, y)
  have hY0_sub : Icc a (a + Δ) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have hY1_sub : Icc (b - Δ) b ⊆ Icc a b := Icc_subset_Icc (by linarith) le_rfl
  have hY_disj : Disjoint (Icc a (a + Δ)) (Icc (b - Δ) b) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2, hy2.1]
  have hY_meas : volume.real (Icc a (a + Δ)) = Δ := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hΔ0.le]
  have hH_int0 : IntegrableOn H₀ (Icc a (a + Δ)) volume := hI_col.mono_set hY0_sub
  have hH_int1 : IntegrableOn (fun y₁ => H₀ (y₁ + (b - a - Δ))) (Icc a (a + Δ)) volume := by
    have hmp : MeasurePreserving (fun y₁ : ℝ => y₁ + (b - a - Δ)) volume volume :=
      measurePreserving_add_right volume (b - a - Δ)
    have hpre_eq : (fun y₁ : ℝ => y₁ + (b - a - Δ)) ⁻¹' Icc (b - Δ) b = Icc a (a + Δ) := by
      ext y₁; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.addRight (b - a - Δ)).measurableEmbedding).mpr
      (hI_col.mono_set hY1_sub)
    rwa [hpre_eq] at hcomp
  have hH_sum : (∫ y₁ in Icc a (a + Δ), H₀ (y₁ + (b - a - Δ))) +
      (∫ y₁ in Icc a (a + Δ), H₀ y₁) ≤ ∫ y in Icc a b, H₀ y := by
    have himg_eq : (fun y₁ : ℝ => y₁ + (b - a - Δ)) '' Icc a (a + Δ) = Icc (b - Δ) b := by
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨y₁, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨h1, h2⟩; refine ⟨y - (b - a - Δ), ⟨by linarith, by linarith⟩, by ring⟩
    have himg : ∫ y₁ in Icc a (a + Δ), H₀ (y₁ + (b - a - Δ)) = ∫ y₂ in Icc (b - Δ) b, H₀ y₂ := by
      rw [← himg_eq, integral_image_eq_integral_abs_deriv_smul
        (f' := fun _ => (1 : ℝ)) measurableSet_Icc]
      · simp
      · exact fun x _ => (hasDerivAt_id x).add_const _ |>.hasDerivWithinAt
      · exact (add_left_injective _).injOn
    rw [himg, add_comm, ← setIntegral_union hY_disj measurableSet_Icc
      hH_int0 (hI_col.mono_set hY1_sub)]
    exact setIntegral_mono_set hI_col (ae_of_all _ fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
      (LE.le.eventuallyLE (Set.union_subset hY0_sub hY1_sub))
  have hY_fin : volume (Icc a (a + Δ)) ≠ ⊤ := measure_Icc_lt_top.ne
  have hstep1' : ∀ y₁ ∈ Icc a (a + Δ),
      2 * (1 - 2 * η) * w * (b - a - Δ) ≤
        (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) +
        w * (H₀ (y₁ + (b - a - Δ)) + H₀ y₁) := hstep1
  have hL2 : ∫ _ in Icc a (a + Δ), (2 * (1 - 2 * η) * w * (b - a - Δ)) =
      Δ * (2 * (1 - 2 * η) * w * (b - a - Δ)) := by
    rw [setIntegral_const, smul_eq_mul, hY_meas]
  have hR2 : ∫ y₁ in Icc a (a + Δ),
      ((∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) +
        w * (H₀ (y₁ + (b - a - Δ)) + H₀ y₁)) =
      Δ * (∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) +
        w * ((∫ y₁ in Icc a (a + Δ), H₀ (y₁ + (b - a - Δ))) +
          (∫ y₁ in Icc a (a + Δ), H₀ y₁)) := by
    rw [integral_add (f := fun _ => _) (g := fun y₁ => w * (H₀ (y₁ + (b - a - Δ)) + H₀ y₁))
      (integrableOn_const hY_fin) ((hH_int1.add hH_int0).const_mul w),
      setIntegral_const, smul_eq_mul, hY_meas,
      integral_const_mul (μ := volume.restrict (Icc a (a + Δ))),
      integral_add (f := fun y₁ => H₀ (y₁ + (b - a - Δ))) (g := H₀) hH_int1 hH_int0]
  have hmono2 := setIntegral_mono_on (integrableOn_const hY_fin)
    ((integrableOn_const hY_fin).add ((hH_int1.add hH_int0).const_mul w))
    measurableSet_Icc hstep1'
  rw [hL2] at hmono2
  change Δ * (2 * (1 - 2 * η) * w * (b - a - Δ)) ≤
    ∫ y₁ in Icc a (a + Δ),
      ((∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) +
        w * (H₀ (y₁ + (b - a - Δ)) + H₀ y₁)) at hmono2
  rw [hR2] at hmono2
  have hfub : ∫ y in Icc a b, H₀ y =
      ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y) := by
    dsimp [H₀]
    refine integral_integral_swap ?_
    have hint_prod : Integrable F
        ((volume.restrict (Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w))).prod (volume.restrict (Icc a b))) := by
      rw [Measure.prod_restrict]
      exact hF_int
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_prod
  have hfin : Δ * (2 * (1 - 2 * η) * w * (b - a - Δ)) ≤
      (Δ + w) * ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y) := by
    nlinarith [hH_sum, hfub]
  have hdiv : 2 * (1 - 2 * η) * w * (b - a - Δ) ≤
      (1 + w / Δ) * ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y) := by
    have hmul := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hΔ0.le)
    have heq1 : Δ⁻¹ * (Δ * (2 * (1 - 2 * η) * w * (b - a - Δ))) =
        2 * (1 - 2 * η) * w * (b - a - Δ) := by field_simp [hΔ0.ne']
    have heq2 : Δ⁻¹ * ((Δ + w) * ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y)) =
        (1 + w / Δ) * ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), ∫ y in Icc a b, F (t, y) := by
      field_simp [hΔ0.ne']
    linarith
  exact hdiv

private lemma stripSet_iUnion_eq (c0 : ℤ) (N : ℕ) (_hN : 1 ≤ N) {H w : ℝ}
    (hw : 0 < w) (hHw : H = 2 * N * w) :
    (⋃ k ∈ Finset.range N,
      Ico (((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) * w)
        ((((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) + 2) * w)) =
      Ico ((c0 : ℝ) * H) (((c0 : ℝ) + 1) * H) := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]
  constructor
  · rintro ⟨k, hk, hlo, hhi⟩
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hlo' : (c0 : ℝ) * H ≤ ((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) * w := by
      push_cast; rw [hHw]
      have : 2 * ((c0 : ℝ) * N) ≤ 2 * ((c0 : ℝ) * N + k) := by linarith
      calc (c0 : ℝ) * (2 * N * w) = (2 * ((c0 : ℝ) * N)) * w := by ring
        _ ≤ (2 * ((c0 : ℝ) * N + k)) * w := mul_le_mul_of_nonneg_right this hw.le
    have hhi' : (((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) + 2) * w ≤ ((c0 : ℝ) + 1) * H := by
      push_cast; rw [hHw]
      have : 2 * ((c0 : ℝ) * N + k) + 2 ≤ 2 * ((c0 : ℝ) * N + N) := by linarith
      calc (2 * ((c0 : ℝ) * N + k) + 2) * w
          ≤ (2 * ((c0 : ℝ) * N + N)) * w := mul_le_mul_of_nonneg_right this hw.le
        _ = ((c0 : ℝ) + 1) * (2 * N * w) := by ring
    exact ⟨hlo'.trans hlo, hhi.trans_le hhi'⟩
  · rintro ⟨hlo, hhi⟩
    let q : ℤ := ⌊(t - (c0 : ℝ) * H) / (2 * w)⌋
    have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg (by linarith) (by positivity))
    have hqN : q < N := by
      rw [Int.floor_lt, div_lt_iff₀ (by positivity)]
      calc t - (c0 : ℝ) * H < ((c0 : ℝ) + 1) * H - (c0 : ℝ) * H := by linarith
        _ = H := by ring
        _ = (N : ℝ) * (2 * w) := by rw [hHw]; ring
    refine ⟨q.toNat, by omega, ?_, ?_⟩
    · have hqeq : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
      rw [hqeq]
      have hfl := (le_div_iff₀ (by positivity : 0 < 2 * w)).mp
        (Int.floor_le ((t - (c0 : ℝ) * H) / (2 * w)))
      push_cast
      rw [show (2 * ((c0 : ℝ) * N + q)) * w = (c0 : ℝ) * (2 * N * w) + (q : ℝ) * (2 * w) by ring,
        ← hHw]
      linarith
    · have hqeq : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0
      rw [hqeq]
      have hfl := (div_lt_iff₀ (by positivity : 0 < 2 * w)).mp
        (Int.lt_floor_add_one ((t - (c0 : ℝ) * H) / (2 * w)))
      push_cast
      rw [show (2 * ((c0 : ℝ) * N + q) + 2) * w =
        (c0 : ℝ) * (2 * N * w) + ((q : ℝ) + 1) * (2 * w) by ring, ← hHw]
      linarith

private lemma stripSet_pairwiseDisjoint (c0 : ℤ) (N : ℕ) {w : ℝ} (hw : 0 < w)
    (I1 : Set ℝ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint (fun k =>
      Ico (((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) * w)
        ((((2 * (c0 * (N : ℤ) + (k : ℤ)) : ℤ) : ℝ) + 2) * w) ×ˢ I1) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨t, y⟩ ⟨ht1, _⟩ ⟨ht2, _⟩
  apply hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
    have hle : (((2 * (c0 * (N : ℤ) + (k₁ : ℤ)) : ℤ) : ℝ) + 2) ≤
        ((2 * (c0 * (N : ℤ) + (k₂ : ℤ)) : ℤ) : ℝ) := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hle hw.le
    linarith [ht1.2, ht2.1]
  · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
    have hle : (((2 * (c0 * (N : ℤ) + (k₂ : ℤ)) : ℤ) : ℝ) + 2) ≤
        ((2 * (c0 * (N : ℤ) + (k₁ : ℤ)) : ℤ) : ℝ) := by push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hle hw.le
    linarith [ht2.2, ht1.1]

private lemma strip_slice_bound {m K M P N : ℕ} {H w Δ η Mg : ℝ}
    (_hH0 : 0 < H) (hw0 : 0 < w) (hΔ0 : 0 < Δ) (hΔH : 2 * Δ < H)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (hN1 : 1 ≤ N)
    (hHw : H = 2 * N * w) (hwΔ : w / Δ = (P : ℝ) / (2 * N))
    (hM_eq : (M : ℤ) = 2 * ((K : ℤ) * N + N))
    (hHD : (1 - (2 : ℝ) / P) * (H * H) ≤ (H - Δ) * H)
    (c : Fin (m + 2) → ℤ) (hc0 : -(K : ℤ) ≤ c 0 ∧ c 0 ≤ K)
    (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ)
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 1))
    (hc_sub : { x : EuclideanSpace ℝ (Fin (m + 2)) |
      ∀ i, (c i : ℝ) * H ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * H } ⊆ Metric.ball 0 1)
    (hMg : ∀ x ∈ { x : EuclideanSpace ℝ (Fin (m + 2)) |
      ∀ i, (c i : ℝ) * H ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * H }, ‖fderiv ℝ g x‖ ≤ Mg)
    (z : Fin m → ℝ)
    (hz : ∀ k : Fin m, (c k.succ.succ : ℝ) * H ≤ z k ∧ z k < ((c k.succ.succ : ℝ) + 1) * H) :
    (1 - 2 * η) * (1 - (2 : ℝ) / P) * (H * H) ≤
      (1 + (P : ℝ) / (2 * N)) *
        ∫ p in Ico ((c 0 : ℝ) * H) (((c 0 : ℝ) + 1) * H) ×ˢ
          Ico ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H),
          ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin (m + 2)) => x 1 * stripH M w η (x 0))
              ((splitE2MeasEquiv m).symm (p.1, p.2, z)) -
            fderiv ℝ g ((splitE2MeasEquiv m).symm (p.1, p.2, z))‖ := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let f : E → ℝ := fun x => x 1 * stripH M w η (x 0)
  let F_E : E → ℝ := fun x => ‖fderiv ℝ f x - fderiv ℝ g x‖
  have hF_meas : Measurable F_E := ((measurable_fderiv ℝ f).sub (measurable_fderiv ℝ g)).norm
  let I0 : Set ℝ := Ico ((c 0 : ℝ) * H) (((c 0 : ℝ) + 1) * H)
  let I1 : Set ℝ := Ico ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H)
  let pt : ℝ × ℝ → E := fun p => (splitE2MeasEquiv m).symm (p.1, p.2, z)
  have hpt_eq : ∀ t y, pt (t, y) = pt (0, 0) + t • basisE 0 + y • basisE 1 := by
    intro t y
    dsimp [pt]
    rw [splitE2_symm_step1 (t := t) (y₁ := 0) (y₂ := y) z,
      splitE2_symm_step0 (t₁ := 0) (t₂ := t) (y := 0) z]
    simp [add_assoc]
  have hpt_cont : Continuous pt := by
    have heq : pt = fun p => pt (0, 0) + p.1 • basisE 0 + p.2 • basisE 1 :=
      funext fun p => hpt_eq p.1 p.2
    rw [heq]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  let F_z : ℝ × ℝ → ℝ := fun p => F_E (pt p)
  have hpt_in_C : ∀ t ∈ Icc ((c 0 : ℝ) * H) (((c 0 : ℝ) + 1) * H),
      ∀ y ∈ Icc ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H),
      pt (t, y) ∈ { x : E | ∀ i, (c i : ℝ) * H ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * H } := by
    intro t ht y hy i
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => ?_)) i
    · simpa [pt, splitE2_symm_apply] using ht
    · simpa [pt, splitE2_symm_apply] using hy
    · have hzk := hz k
      simpa [pt, splitE2_symm_apply] using ⟨hzk.1, hzk.2.le⟩
  have hFz_int_box : IntegrableOn F_z
      (Icc ((c 0 : ℝ) * H) (((c 0 : ℝ) + 1) * H) ×ˢ Icc ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H))
      volume := by
    refine (integrableOn_const (C := 1 + Mg) (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).mono'
      (hF_meas.comp hpt_cont.measurable).aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem (isClosed_Icc.prod isClosed_Icc).measurableSet (fun p hp => ?_)
    have hpC := hpt_in_C p.1 hp.1 p.2 hp.2
    have hfx : ‖fderiv ℝ f (pt p)‖ ≤ 1 := by
      by_cases hdf : DifferentiableAt ℝ f (pt p)
      · exact (stripFunc_differentiableAt_iff M hw0 hη0 hη1 (pt p) hdf).fderiv ▸
          (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
            rw [Real.norm_eq_abs]
            exact mul_le_one₀ (stripH_abs_le_one M hw0 hη0 hη1 _) (norm_nonneg _)
              (norm_coordCLM_le_one 1))
      · simp [fderiv_zero_of_not_differentiableAt hdf]
    have hnrm : ‖F_z p‖ = ‖fderiv ℝ f (pt p) - fderiv ℝ g (pt p)‖ := norm_norm _
    rw [hnrm]
    exact (norm_sub_le _ _).trans (add_le_add hfx (hMg (pt p) hpC))
  have hFz_int : IntegrableOn F_z (I0 ×ˢ I1) volume :=
    hFz_int_box.mono_set (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  let stripSet : ℕ → Set ℝ := fun k =>
    let j : ℤ := 2 * (c 0 * (N : ℤ) + (k : ℤ))
    Ico ((j : ℝ) * w) (((j : ℝ) + 2) * w)
  have hI0_part : (⋃ k ∈ Finset.range N, stripSet k) = I0 :=
    stripSet_iUnion_eq (c 0) N hN1 hw0 hHw
  have hstrip_disj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k => stripSet k ×ˢ I1) :=
    stripSet_pairwiseDisjoint (c 0) N hw0 I1
  have hpart_prod : (⋃ k ∈ Finset.range N, stripSet k ×ˢ I1) = I0 ×ˢ I1 := by
    ext ⟨t, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, exists_prop]
    rw [← hI0_part]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hk, ht, hy⟩ => ⟨⟨k, hk, ht⟩, hy⟩,
      fun ⟨⟨k, hk, ht⟩, hy⟩ => ⟨k, hk, ht, hy⟩⟩
  have hsum_int : ∫ p in I0 ×ˢ I1, F_z p =
      ∑ k ∈ Finset.range N, ∫ p in stripSet k ×ˢ I1, F_z p := by
    rw [← hpart_prod, integral_biUnion_finset (Finset.range N)
      (fun k _ => measurableSet_Ico.prod measurableSet_Ico) hstrip_disj
      (fun k hk => hFz_int.mono_set (by
        rw [← hpart_prod]; exact subset_biUnion_of_mem (u := fun k => stripSet k ×ˢ I1) hk))]
  have hpair_k : ∀ k ∈ Finset.range N,
      2 * (1 - 2 * η) * w * (H - Δ) ≤
        (1 + (P : ℝ) / (2 * N)) * ∫ p in stripSet k ×ˢ I1, F_z p := by
    intro k hk
    let j : ℤ := 2 * (c 0 * (N : ℤ) + (k : ℤ))
    have hj_even : Even j := ⟨c 0 * N + k, by dsimp [j]; ring⟩
    have hkN : (k : ℤ) < N := by exact_mod_cast Finset.mem_range.mp hk
    have hk0 : (0 : ℤ) ≤ k := by positivity
    have hN0 : (0 : ℤ) ≤ N := by positivity
    have h1M : -(K : ℤ) * N ≤ c 0 * N := mul_le_mul_of_nonneg_right hc0.1 hN0
    have h2M : c 0 * N ≤ K * N := mul_le_mul_of_nonneg_right hc0.2 hN0
    have hj_eq : j = 2 * (c 0 * N + k) := rfl
    have hj0 : j ∈ Finset.Ico (-M : ℤ) M := by
      rw [Finset.mem_Ico]; constructor <;> linarith
    have hj1 : j + 1 ∈ Finset.Ico (-M : ℤ) M := by
      rw [Finset.mem_Ico]; constructor <;> linarith
    have hsub_jk : ∀ t ∈ Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w),
        ∀ y ∈ Icc ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H),
        pt (t, y) ∈ Metric.ball (0 : E) 1 := by
      intro t ht y hy
      refine hc_sub (hpt_in_C t ?_ y hy)
      have hk0r : (0 : ℝ) ≤ k := by positivity
      have hk1r : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hlo' : (c 0 : ℝ) * H ≤ (j : ℝ) * w := by
        calc (c 0 : ℝ) * H = (2 * ((c 0 : ℝ) * N)) * w := by rw [hHw]; ring
          _ ≤ (j : ℝ) * w :=
              mul_le_mul_of_nonneg_right (by dsimp [j]; push_cast; linarith) hw0.le
      have hhi' : ((j : ℝ) + 2) * w ≤ ((c 0 : ℝ) + 1) * H := by
        calc ((j : ℝ) + 2) * w
            ≤ (2 * ((c 0 : ℝ) * N + N)) * w :=
              mul_le_mul_of_nonneg_right (by dsimp [j]; push_cast; linarith) hw0.le
          _ = ((c 0 : ℝ) + 1) * H := by rw [hHw]; ring
      exact ⟨hlo'.trans ht.1, ht.2.trans hhi'⟩
    have hftc := ftc_strip_pair_bound M hw0 hη0 hη1 hj_even hj0 hj1 hΔ0
      (by linarith [hΔH] : 2 * Δ < ((c 1 : ℝ) + 1) * H - (c 1 : ℝ) * H)
      hg_cd hsub_jk
    have hba : ((c 1 : ℝ) + 1) * H - (c 1 : ℝ) * H - Δ = H - Δ := by ring
    rw [hba, hwΔ] at hftc
    have heq_int : ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w),
        ∫ y in Icc ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H), F_z (t, y) =
        ∫ p in stripSet k ×ˢ I1, F_z p := by
      have hint_sub : IntegrableOn F_z (stripSet k ×ˢ I1) volume :=
        hFz_int.mono_set (by
          rw [← hpart_prod]; exact subset_biUnion_of_mem (u := fun k => stripSet k ×ˢ I1) hk)
      have hprod_eq : ∫ p in stripSet k ×ˢ I1, F_z p =
          ∫ t in stripSet k, ∫ y in I1, F_z (t, y) := by
        simpa [Measure.volume_eq_prod] using
          setIntegral_prod F_z (by rwa [← Measure.volume_eq_prod] :
            IntegrableOn F_z (stripSet k ×ˢ I1) (volume.prod volume))
      rw [hprod_eq]
      have h_inner : ∀ t, ∫ y in Icc ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H), F_z (t, y) =
          ∫ y in I1, F_z (t, y) := fun t => by
        dsimp [I1]
        rw [integral_Icc_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
      simp_rw [h_inner]
      change ∫ t in Icc ((j : ℝ) * w) (((j : ℝ) + 2) * w), _ = ∫ t in stripSet k, _
      rw [integral_Icc_eq_integral_Ioc]
      exact integral_Ico_eq_integral_Ioc.symm
    rw [← heq_int]
    exact hftc
  have htot := Finset.sum_le_sum hpair_k
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← hsum_int] at htot
  have hNw : (N : ℝ) * (2 * (1 - 2 * η) * w * (H - Δ)) = (1 - 2 * η) * (H - Δ) * H := by
    rw [hHw]; ring
  rw [hNw] at htot
  calc
    (1 - 2 * η) * (1 - (2 : ℝ) / P) * (H * H)
      = (1 - 2 * η) * ((1 - (2 : ℝ) / P) * (H * H)) := by ring
    _ ≤ (1 - 2 * η) * ((H - Δ) * H) := mul_le_mul_of_nonneg_left hHD (by linarith)
    _ = (1 - 2 * η) * (H - Δ) * H := by ring
    _ ≤ (1 + (P : ℝ) / (2 * N)) * ∫ p in I0 ×ˢ I1, F_z p := htot

private lemma prod_bound_ineq {α ε η factor : ℝ} {P N : ℕ}
    (hα : α = 1 - ε) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη_le : 2 * η ≤ ε / 8) (hP : (2 : ℝ) / P < ε / 8)
    (hN : (P : ℝ) / (2 * N) < ε / 8)
    (hfac : factor = (1 - 2 * η) * (1 - (2 : ℝ) / P) / (1 + (P : ℝ) / (2 * N))) :
    α ≤ factor * (1 - ε / 4) := by
  have h1 : 1 - ε / 2 ≤ (1 - 2 * η) * (1 - (2 : ℝ) / P) := by
    have h2P : (2 : ℝ) / P ≤ ε / 8 := hP.le
    nlinarith
  have h2 : (1 - ε / 2) * (1 - ε / 4) ≥ 1 - 3 * ε / 4 := by nlinarith
  have h3 : 1 + (P : ℝ) / (2 * N) ≤ 1 + ε / 8 := by linarith [hN]
  have hnum : 1 - 3 * ε / 4 ≥ (1 - ε) * (1 + ε / 8) := by nlinarith
  have hpos_den : 0 < 1 + (P : ℝ) / (2 * N) := by positivity
  rw [hfac, div_mul_eq_mul_div, le_div_iff₀ hpos_den]
  calc
    α * (1 + (P : ℝ) / (2 * N)) = (1 - ε) * (1 + (P : ℝ) / (2 * N)) := by rw [hα]
    _ ≤ (1 - ε) * (1 + ε / 8) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ 1 - 3 * ε / 4 := hnum
    _ ≤ (1 - ε / 2) * (1 - ε / 4) := h2
    _ ≤ (1 - 2 * η) * (1 - (2 : ℝ) / P) * (1 - ε / 4) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)

lemma case_ge_two_lower (m : ℕ) :
    let E := EuclideanSpace ℝ (Fin (m + 2))
    let Ω : Set E := Metric.ball 0 1
    let 𝒟 : Set (E → ℝ) :=
      { f | ContinuousOn f Ω ∧ (∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ f x) ∧
            ∀ x ∈ Ω, DifferentiableAt ℝ f x → ‖fderiv ℝ f x‖ ≤ 1 }
    1 ≤ (volume Ω)⁻¹ *
      ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
        ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ := by
  intro E Ω 𝒟
  have hpos : 0 < volume Ω := volume_ball_pos (by omega : 1 ≤ m + 2)
  have hlt : volume Ω < ⊤ := volume_ball_lt_top
  refine ENNReal.le_of_forall_pos_le_add (fun δ hδ _ => ?_)
  by_cases hδ1 : (1 : ℝ≥0∞) ≤ δ
  · exact le_trans hδ1 le_add_self
  push Not at hδ1
  let δr : ℝ := (δ : ℝ)
  have hδr0 : 0 < δr := NNReal.coe_pos.mpr hδ
  have hδr1 : δr < 1 := by exact_mod_cast hδ1
  let α : ℝ := 1 - δr / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hαδ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α + δ := by
    have hδ_eq : (δ : ℝ≥0∞) = ENNReal.ofReal δr := (ENNReal.ofReal_coe_nnreal).symm
    rw [hδ_eq, ← ENNReal.ofReal_add hα0.le hδr0.le]
    simpa [α] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ (1 - δr / 2) + δr)
  suffices hsuff : ENNReal.ofReal α * volume Ω ≤
      ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
        ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ by
    have hmul : ENNReal.ofReal α ≤
        (volume Ω)⁻¹ * ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
          ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ := by
      calc
        ENNReal.ofReal α = (volume Ω)⁻¹ * (ENNReal.ofReal α * volume Ω) := by
          rw [← mul_assoc, mul_comm (volume Ω)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hpos.ne' hlt.ne,
            mul_one]
        _ ≤ _ := by gcongr
    exact hαδ.trans (by gcongr)
  let ε : ℝ := 1 - α
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  -- Choose r ∈ (0, 1) with 1 - ε/4 ≤ r^(m+2)
  have hr_ex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - ε / 4 ≤ r ^ (m + 2) := by
    have htend : Tendsto (fun r : ℝ => r ^ (m + 2)) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (m + 2))) :=
      (continuous_id.pow (m + 2)).continuousWithinAt.tendsto
    rw [one_pow] at htend
    have hmem : ∀ᶠ r in 𝓝[<] (1 : ℝ), (0 < r ∧ r < 1) ∧ 1 - ε / 4 < r ^ (m + 2) :=
      Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
        (htend (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1)))
    obtain ⟨r, ⟨hr0, hr1⟩, hrp⟩ := hmem.exists
    exact ⟨r, hr0, hr1, hrp.le⟩
  obtain ⟨r, hr0, hr1, hrpow⟩ := hr_ex
  -- Choose K ≥ 1 with √(m+2) / K < 1 - r
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ Real.sqrt (m + 2 : ℝ) / K < 1 - r := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.sqrt (m + 2 : ℝ) / (1 - r))
    refine ⟨max K₀ 1, le_max_right _ _, ?_⟩
    have hKm : (K₀ : ℝ) ≤ max K₀ 1 := by exact_mod_cast le_max_left K₀ 1
    have hKpos : (0 : ℝ) < (max K₀ 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hKpos]
    have h1 : Real.sqrt (m + 2 : ℝ) < K₀ * (1 - r) := (div_lt_iff₀ (by linarith : 0 < 1 - r)).mp hK₀
    nlinarith [hKm, (by linarith : 0 < 1 - r)]
  let H : ℝ := (1 : ℝ) / K
  have hH0 : 0 < H := by positivity
  -- Choose P ≥ 4 with 2 / P < ε / 8
  obtain ⟨P, hP4, hP⟩ : ∃ P : ℕ, 4 ≤ P ∧ (2 : ℝ) / P < ε / 8 := by
    obtain ⟨P₀, hP₀⟩ := exists_nat_gt (16 / ε)
    refine ⟨max P₀ 4, le_max_right _ _, ?_⟩
    have hPm : (P₀ : ℝ) ≤ max P₀ 4 := by exact_mod_cast le_max_left P₀ 4
    have hPpos : (0 : ℝ) < (max P₀ 4 : ℕ) := by positivity
    rw [div_lt_iff₀ hPpos]
    have h1 : 16 < (P₀ : ℝ) * ε := (div_lt_iff₀ hε0).mp hP₀
    nlinarith [hPm, hε0]
  let Δ : ℝ := H / P
  have hΔ0 : 0 < Δ := by positivity
  have hΔH : 2 * Δ < H := by
    dsimp [Δ]
    have hP4r : (4 : ℝ) ≤ P := by exact_mod_cast hP4
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  let η : ℝ := min (1 / 8 : ℝ) (ε / 16)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (P : ℝ) / (2 * N) < ε / 8 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (P : ℝ) / ε)
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    have hNm : (N₀ : ℝ) ≤ max N₀ 1 := by exact_mod_cast le_max_left N₀ 1
    have hNpos : (0 : ℝ) < (max N₀ 1 : ℕ) := by positivity
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ↑(max N₀ 1))]
    have h1 : 4 * (P : ℝ) < (N₀ : ℝ) * ε := (div_lt_iff₀ hε0).mp hN₀
    nlinarith [hNm, hε0]
  let w : ℝ := H / (2 * N)
  have hw0 : 0 < w := by positivity
  have hwΔ : w / Δ = (P : ℝ) / (2 * N) := by
    dsimp [w, Δ]
    field_simp [hH0.ne', (show (P : ℝ) ≠ 0 by positivity), (show (N : ℝ) ≠ 0 by positivity)]
  let M : ℕ := 2 * (K + 1) * N
  let f : E → ℝ := fun x => x 1 * stripH M w η (x 0)
  have hf_mem : f ∈ 𝒟 := by
    refine ⟨?_, ?_, ?_⟩
    · exact ((coordCLM 1).continuous.mul
        ((stripH_continuous M hw0 hη0 hη1).comp (coordCLM 0).continuous)).continuousOn
    · refine ae_restrict_of_ae ?_
      have hqmp : Measure.QuasiMeasurePreserving (fun x : E => x 0) volume (volume : Measure ℝ) := by
        have h1 := (volume_preserving_splitE2 m).quasiMeasurePreserving
        have h2 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (ℝ × (Fin m → ℝ)))))
        exact h2.comp h1
      filter_upwards [hqmp.ae (stripH_ae_differentiableAt M hw0 hη0 hη1)] with x hx
      exact (stripFunc_hasFDerivAt_of_diff M hw0 hη0 hη1 x hx).differentiableAt
    · intro x _ hdx
      have hhas := stripFunc_differentiableAt_iff M hw0 hη0 hη1 x hdx
      rw [hhas.fderiv]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_one₀ (stripH_abs_le_one M hw0 hη0 hη1 _) (norm_nonneg _)
        (norm_coordCLM_le_one 1)
  refine le_iSup₂_of_le f hf_mem ?_
  refine le_iInf₂ (fun g hg_cd => ?_)
  -- Good cubes covering ball 0 r
  let C_closed : (Fin (m + 2) → ℤ) → Set E := fun c =>
    { x | ∀ i, (c i : ℝ) * H ≤ x i ∧ x i ≤ ((c i : ℝ) + 1) * H }
  let Q_open : (Fin (m + 2) → ℤ) → Set E := fun c =>
    { x | ∀ i, (c i : ℝ) * H ≤ x i ∧ x i < ((c i : ℝ) + 1) * H }
  let S_all : Finset (Fin (m + 2) → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-K : ℤ) K)
  classical
  let S_good : Finset (Fin (m + 2) → ℤ) := S_all.filter (fun c => C_closed c ⊆ Ω)
  have hball_sub : Metric.ball (0 : E) r ⊆ ⋃ c ∈ S_good, Q_open c := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    let c : Fin (m + 2) → ℤ := fun i => ⌊x i / H⌋
    have hc_mem : x ∈ Q_open c := by
      intro i
      refine ⟨(le_div_iff₀ hH0).mp (Int.floor_le _), (div_lt_iff₀ hH0).mp (Int.lt_floor_add_one _)⟩
    have hc_all : c ∈ S_all := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxi : |x i| < 1 := lt_trans (lt_of_le_of_lt (PiLp.norm_apply_le x i) hx) hr1
      rw [abs_lt] at hxi
      have hKpos : (0 : ℝ) < K := by positivity
      have hdiv1 : (-K : ℝ) < x i / H := by
        dsimp [H]; rw [div_eq_mul_inv, one_div, inv_inv]; nlinarith [hxi.1, hKpos]
      have hdiv2 : x i / H < (K : ℝ) := by
        dsimp [H]; rw [div_eq_mul_inv, one_div, inv_inv]; nlinarith [hxi.2, hKpos]
      constructor
      · exact Int.le_floor.mpr (by exact_mod_cast hdiv1.le)
      · exact Int.floor_le_iff.mpr (by exact_mod_cast (by linarith : x i / H < (K : ℝ) + 1))
    have hc_good : C_closed c ⊆ Ω := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      have hdist : ‖y - x‖ ≤ Real.sqrt (m + 2 : ℝ) * H := by
        calc
          ‖y - x‖ = Real.sqrt (∑ i : Fin (m + 2), ‖(y - x) i‖ ^ 2) := by
            rw [EuclideanSpace.norm_eq]
          _ ≤ Real.sqrt (∑ _ : Fin (m + 2), H ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
            have hyi := hy i
            have hxi := hc_mem i
            have habs : |y i - x i| ≤ H := by
              rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2, hxi.1, hxi.2]
            rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs]; exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
          _ = Real.sqrt (m + 2 : ℝ) * H := by
            simp [Finset.sum_const, nsmul_eq_mul,
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m + 2), Real.sqrt_sq hH0.le]
      have hKH : Real.sqrt (m + 2 : ℝ) * H < 1 - r := by
        dsimp [H]; simpa [div_eq_mul_inv] using hK
      exact calc
        ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ < r + (1 - r) := add_lt_add_of_lt_of_le hx (le_trans hdist hKH.le)
        _ = 1 := by ring
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc_all, hc_good⟩, hc_mem⟩
  -- Compare each good cube Q_open c!
  let factor : ℝ := (1 - 2 * η) * (1 - (2 : ℝ) / P) / (1 + (P : ℝ) / (2 * N))
  have hfactor_pos : 0 < factor := by
    dsimp [factor]
    have hP4r : (4 : ℝ) ≤ P := by exact_mod_cast hP4
    refine div_pos (mul_pos (by linarith) (by rw [sub_pos, div_lt_one (by positivity)]; linarith))
      (by positivity)
  have hcube_bound : ∀ c ∈ S_good,
      ENNReal.ofReal factor * volume (Q_open c) ≤
        ∫⁻ x in Q_open c, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ := by
    intro c hc
    have hc_all : c ∈ S_all := (Finset.mem_filter.mp hc).1
    have hc_sub : C_closed c ⊆ Ω := (Finset.mem_filter.mp hc).2
    have hc0 : - (K : ℤ) ≤ c 0 ∧ c 0 ≤ K := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc_all 0)
    -- Split Q_open c via splitE2MeasEquiv m!
    let I0 : Set ℝ := Ico ((c 0 : ℝ) * H) (((c 0 : ℝ) + 1) * H)
    let I1 : Set ℝ := Ico ((c 1 : ℝ) * H) (((c 1 : ℝ) + 1) * H)
    let Iz : Set (Fin m → ℝ) :=
      { z | ∀ k : Fin m, (c k.succ.succ : ℝ) * H ≤ z k ∧ z k < ((c k.succ.succ : ℝ) + 1) * H }
    have hpreQ : (splitE2MeasEquiv m) ⁻¹' (I0 ×ˢ (I1 ×ˢ Iz)) = Q_open c := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, splitE2_apply, I0, I1, Iz, Q_open,
        Set.mem_Ico, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1, hk⟩ i
        exact Fin.cases h0 (Fin.cases h1 hk) i
      · intro hx
        exact ⟨hx 0, hx 1, fun k => hx k.succ.succ⟩
    have hQ_meas : MeasurableSet (Q_open c) := by
      have hQeq : Q_open c = ⋂ i : Fin (m + 2),
          (fun x : E => x i) ⁻¹' Ico ((c i : ℝ) * H) (((c i : ℝ) + 1) * H) := by
        ext x; simp [Q_open]
      rw [hQeq]
      exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage (coordCLM i).continuous.measurable)
    -- Compute volume (Q_open c) and bound ∫⁻ in Q_open c using FTC on each (z, k)!
    let F_E : E → ℝ := fun x => ‖fderiv ℝ f x - fderiv ℝ g x‖
    have hF_meas : Measurable F_E := ((measurable_fderiv ℝ f).sub (measurable_fderiv ℝ g)).norm
    -- Actually work with IntegrableOn F_E (C_closed c) so ENNReal.ofReal matches ∫⁻!
    have hC_comp : IsCompact (C_closed c) := by
      have hCeq : C_closed c =
          (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)) ''
            (Set.pi Set.univ fun i => Icc ((c i : ℝ) * H) (((c i : ℝ) + 1) * H)) := by
        ext x
        simp only [C_closed, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
          Set.mem_ofPred_eq]
        constructor
        · intro hx; refine ⟨fun i => x i, fun i => hx i, rfl⟩
        · rintro ⟨y, hy, rfl⟩ i; exact hy i
      rw [hCeq]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    have hg_cont_C : ContinuousOn (fderiv ℝ g) (C_closed c) :=
      (hg_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hc_sub
    obtain ⟨Mg, hMg⟩ := hC_comp.exists_bound_of_continuousOn hg_cont_C
    have hF_int_C : IntegrableOn F_E (C_closed c) volume := by
      refine (integrableOn_const (C := 1 + Mg) (hs := hC_comp.measure_lt_top.ne)).mono'
        hF_meas.aestronglyMeasurable.restrict ?_
      refine ae_restrict_of_forall_mem hC_comp.measurableSet (fun x hx => ?_)
      have hfx : ‖fderiv ℝ f x‖ ≤ 1 := by
        by_cases hdf : DifferentiableAt ℝ f x
        · exact (stripFunc_differentiableAt_iff M hw0 hη0 hη1 x hdf).fderiv ▸
            (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
              rw [Real.norm_eq_abs]
              exact mul_le_one₀ (stripH_abs_le_one M hw0 hη0 hη1 _) (norm_nonneg _)
                (norm_coordCLM_le_one 1))
        · simp [fderiv_zero_of_not_differentiableAt hdf]
      have hnrm : ‖F_E x‖ = ‖fderiv ℝ f x - fderiv ℝ g x‖ := norm_norm _
      rw [hnrm]
      exact (norm_sub_le _ _).trans (add_le_add hfx (hMg x hx))
    have hQ_sub_C : Q_open c ⊆ C_closed c := fun x hx i => ⟨(hx i).1, (hx i).2.le⟩
    have hF_int_Q : IntegrableOn F_E (Q_open c) volume := hF_int_C.mono_set hQ_sub_C
    rw [show ∫⁻ x in Q_open c, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ = ENNReal.ofReal (∫ x in Q_open c, F_E x) by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int_Q (ae_of_all _ fun _ => norm_nonneg _)]
      refine setLIntegral_congr_fun hQ_meas (fun x _ => ?_)
      exact (ofReal_norm (fderiv ℝ f x - fderiv ℝ g x)).symm]
    have hvolQ : volume (Q_open c) = ENNReal.ofReal (volume.real (Q_open c)) :=
      (ENNReal.ofReal_toReal (hC_comp.measure_lt_top.trans_le' (measure_mono hQ_sub_C) |>.ne)).symm
    rw [hvolQ, ← ENNReal.ofReal_mul hfactor_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Now purely in ℝ: factor * volume.real (Q_open c) ≤ ∫ x in Q_open c, F_E x!
    let eZ : E ≃ᵐ (Fin m → ℝ) × (ℝ × ℝ) :=
      (splitE2MeasEquiv m).trans ((MeasurableEquiv.prodAssoc).symm.trans (MeasurableEquiv.prodComm))
    have hmp_eZ : MeasurePreserving eZ volume volume := by
      have hcomm : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × ℝ) × (Fin m → ℝ) ≃ᵐ
          (Fin m → ℝ) × (ℝ × ℝ)) volume volume :=
        ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
      exact (hcomm.comp (volume_preserving_prodAssoc).symm).comp (volume_preserving_splitE2 m)
    have heZ_symm : ∀ z p, eZ.symm (z, p) = (splitE2MeasEquiv m).symm (p.1, p.2, z) := fun z p => rfl
    have heZ_apply : ∀ x : E, eZ x = (fun k : Fin m => x k.succ.succ, (x 0, x 1)) := fun _ => rfl
    have hpreQ_eZ : eZ ⁻¹' (Iz ×ˢ (I0 ×ˢ I1)) = Q_open c := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, heZ_apply, I0, I1, Iz, Q_open, Set.mem_Ico,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hk, h0, h1⟩ i
        exact Fin.cases h0 (Fin.cases h1 hk) i
      · intro hx
        exact ⟨fun k => hx k.succ.succ, hx 0, hx 1⟩
    have hvolQ_eq : volume.real (Q_open c) = H * H * volume.real Iz := by
      rw [← hpreQ_eZ]
      simp only [Measure.real, hmp_eZ.measure_preimage_emb eZ.measurableEmbedding,
        Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
      have hI0 : (volume I0).toReal = H := by
        simp [I0, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith : 0 ≤
          ((c 0 : ℝ) + 1) * H - (c 0 : ℝ) * H)]; ring
      have hI1 : (volume I1).toReal = H := by
        simp [I1, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith : 0 ≤
          ((c 1 : ℝ) + 1) * H - (c 1 : ℝ) * H)]; ring
      rw [hI0, hI1]; ring
    have hint_eZ : IntegrableOn (fun q => F_E (eZ.symm q)) (Iz ×ˢ (I0 ×ˢ I1)) volume := by
      rw [← hpreQ_eZ] at hF_int_Q
      exact (hmp_eZ.integrableOn_comp_preimage eZ.measurableEmbedding).mp
        (by simpa [Function.comp_def] using hF_int_Q)
    have hI_eq : ∫ x in Q_open c, F_E x =
        ∫ z in Iz, ∫ p in I0 ×ˢ I1, F_E ((splitE2MeasEquiv m).symm (p.1, p.2, z)) := by
      have hstep : ∫ x in eZ ⁻¹' (Iz ×ˢ (I0 ×ˢ I1)), F_E x =
          ∫ q in Iz ×ˢ (I0 ×ˢ I1), F_E (eZ.symm q) := by
        simpa using hmp_eZ.setIntegral_preimage_emb eZ.measurableEmbedding
          (fun q => F_E (eZ.symm q)) (Iz ×ˢ (I0 ×ˢ I1))
      rw [← hpreQ_eZ, hstep]
      exact setIntegral_prod _ hint_eZ
    have hIz_meas : MeasurableSet Iz := by
      have hIz_eq : Iz = ⋂ k : Fin m, (fun z : Fin m → ℝ => z k) ⁻¹'
          Ico ((c k.succ.succ : ℝ) * H) (((c k.succ.succ : ℝ) + 1) * H) := by
        ext z; simp [Iz]
      rw [hIz_eq]
      exact MeasurableSet.iInter (fun k => measurableSet_Ico.preimage (measurable_pi_apply k))
    have hIz_fin : volume Iz < ⊤ := by
      have hle : volume (Iz ×ˢ (I0 ×ˢ I1)) < ⊤ := by
        rw [← hmp_eZ.measure_preimage_emb eZ.measurableEmbedding, hpreQ_eZ]
        exact hC_comp.measure_lt_top.trans_le' (measure_mono hQ_sub_C)
      rw [Measure.volume_eq_prod, Measure.prod_prod] at hle
      have hI0p : 0 < volume I0 := by
        dsimp [I0]; rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hI1p : 0 < volume I1 := by
        dsimp [I1]; rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hI01_pos : 0 < volume (I0 ×ˢ I1) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_pos hI0p.ne' hI1p.ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hI01_pos.ne'] at hle
      exact lt_irrefl ⊤ hle
    have hHw : H = 2 * N * w := by
      dsimp [w]; field_simp [(show (N : ℝ) ≠ 0 by positivity)]
    have hM_eq : (M : ℤ) = 2 * ((K : ℤ) * N + N) := by dsimp [M]; ring
    have hHD : (1 - (2 : ℝ) / P) * (H * H) ≤ (H - Δ) * H := by
      dsimp [Δ]
      have hle : (1 - (2 : ℝ) / P) * H ≤ H - H / P := by
        have : H / P ≤ 2 / P * H := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hH0.le
    have hslice : ∀ z ∈ Iz, (1 - 2 * η) * (1 - (2 : ℝ) / P) * (H * H) ≤
        (1 + (P : ℝ) / (2 * N)) *
          ∫ p in I0 ×ˢ I1, F_E ((splitE2MeasEquiv m).symm (p.1, p.2, z)) := fun z hz =>
      strip_slice_bound hH0 hw0 hΔ0 hΔH hη0 hη1 hN1 hHw hwΔ hM_eq hHD c hc0 g hg_cd hc_sub
        hMg z hz
    have hint_eZ' : Integrable (fun q => F_E (eZ.symm q))
        ((volume.restrict Iz).prod (volume.restrict (I0 ×ˢ I1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_eZ
    have hZ_int : IntegrableOn (fun z => ∫ p in I0 ×ˢ I1, F_E ((splitE2MeasEquiv m).symm (p.1, p.2, z)))
        Iz volume := hint_eZ'.integral_prod_left
    have hconst_int : IntegrableOn (fun _ : Fin m → ℝ => factor * (H * H)) Iz volume :=
      integrableOn_const hIz_fin.ne
    have hfin := setIntegral_mono_on hconst_int hZ_int hIz_meas (fun z hz => by
      have hs := hslice z hz
      have hden : 0 < 1 + (P : ℝ) / (2 * N) := by positivity
      calc
        factor * (H * H) = ((1 - 2 * η) * (1 - (2 : ℝ) / P) * (H * H)) / (1 + (P : ℝ) / (2 * N)) := by
            dsimp [factor]; ring
        _ ≤ ∫ p in I0 ×ˢ I1, F_E ((splitE2MeasEquiv m).symm (p.1, p.2, z)) :=
            (div_le_iff₀ hden).mpr (by linarith))
    rw [setIntegral_const, smul_eq_mul] at hfin
    rw [hvolQ_eq, hI_eq]
    have heq_vol : factor * (H * H * volume.real Iz) = volume.real Iz * (factor * (H * H)) := by ring
    linarith [hfin, heq_vol]
  have hdisj : (S_good : Set (Fin (m + 2) → ℤ)).PairwiseDisjoint Q_open := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext i
    by_contra hci
    rcases lt_or_gt_of_ne hci with hlt | hgt
    · have hle : ((c₁ i : ℝ) + 1) * H ≤ (c₂ i : ℝ) * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hH0.le
      linarith [(hx1 i).2, (hx2 i).1]
    · have hle : ((c₂ i : ℝ) + 1) * H ≤ (c₁ i : ℝ) * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hH0.le
      linarith [(hx2 i).2, (hx1 i).1]
  have hmeas_Q : ∀ c ∈ S_good, MeasurableSet (Q_open c) := by
    intro c _
    have hQeq : Q_open c = ⋂ i : Fin (m + 2),
        (fun x : E => x i) ⁻¹' Ico ((c i : ℝ) * H) (((c i : ℝ) + 1) * H) := by
      ext x; simp [Q_open]
    rw [hQeq]
    exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage (coordCLM i).continuous.measurable)
  have hU_sub : (⋃ c ∈ S_good, Q_open c) ⊆ Ω := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact (Finset.mem_filter.mp hc).2 (fun i => ⟨(hxc i).1, (hxc i).2.le⟩)
  have hsum_Q : volume (Metric.ball (0 : E) r) ≤ ∑ c ∈ S_good, volume (Q_open c) := by
    calc
      volume (Metric.ball (0 : E) r) ≤ volume (⋃ c ∈ S_good, Q_open c) := measure_mono hball_sub
      _ = ∑ c ∈ S_good, volume (Q_open c) := measure_biUnion_finset hdisj hmeas_Q
  have hball_r : ENNReal.ofReal (1 - ε / 4) * volume Ω ≤ volume (Metric.ball (0 : E) r) := by
    have hr_ball : volume (Metric.ball (0 : E) r) = ENNReal.ofReal (r ^ (m + 2)) * volume Ω := by
      rw [Measure.addHaar_ball volume (0 : E) hr0.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr0.le]
    rw [hr_ball]
    gcongr
  have hsum_int : ∑ c ∈ S_good, ∫⁻ x in Q_open c, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ ≤
      ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ := by
    rw [← lintegral_biUnion_finset hdisj hmeas_Q]
    exact lintegral_mono' (Measure.restrict_mono hU_sub le_rfl) le_rfl
  have hprod_le : ENNReal.ofReal α ≤ ENNReal.ofReal factor * ENNReal.ofReal (1 - ε / 4) := by
    rw [← ENNReal.ofReal_mul hfactor_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hη_le : 2 * η ≤ ε / 8 := by linarith [min_le_right (1 / 8 : ℝ) (ε / 16)]
    exact prod_bound_ineq (by dsimp [ε]; ring) hε0 hε1 hη_le hP hN rfl
  calc
    ENNReal.ofReal α * volume Ω
      ≤ (ENNReal.ofReal factor * ENNReal.ofReal (1 - ε / 4)) * volume Ω := by gcongr
    _ = ENNReal.ofReal factor * (ENNReal.ofReal (1 - ε / 4) * volume Ω) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal factor * volume (Metric.ball (0 : E) r) := by gcongr
    _ ≤ ENNReal.ofReal factor * ∑ c ∈ S_good, volume (Q_open c) := by gcongr
    _ = ∑ c ∈ S_good, ENNReal.ofReal factor * volume (Q_open c) := Finset.mul_sum _ _ _
    _ ≤ ∑ c ∈ S_good, ∫⁻ x in Q_open c, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ :=
        Finset.sum_le_sum hcube_bound
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ := hsum_int

end CaseGeTwo

end OMA.Proof_mo_402826

section Solution

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_402826.main := by
  intro n hn E Ω 𝒟
  have hpos : 0 < volume Ω := OMA.Proof_mo_402826.volume_ball_pos hn
  have hlt : volume Ω < ⊤ := OMA.Proof_mo_402826.volume_ball_lt_top
  split_ifs with hn1
  · subst hn1
    have hsup : ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
        ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ = 0 := by
      refine le_antisymm ?_ bot_le
      refine iSup₂_le (fun f hf => ?_)
      exact (OMA.Proof_mo_402826.case_one_inf_zero f hf.2.1 hf.2.2).le
    rw [hsup, mul_zero]
  · refine le_antisymm ?_ ?_
    · have hsup : ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
          ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ ≤ volume Ω :=
        iSup₂_le (fun f hf => OMA.Proof_mo_402826.upper_bound_inf hf.2.2)
      calc
        (volume Ω)⁻¹ * ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
            ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ
          ≤ (volume Ω)⁻¹ * volume Ω := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel hpos.ne' hlt.ne
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact OMA.Proof_mo_402826.case_ge_two_lower m

end Solution

