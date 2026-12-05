import OMAStatements.S_mo_492638

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

open OMA.S_mo_492638

namespace OMA.S_mo_492638_Proof

private noncomputable def w (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

private lemma w_pos (x : ℝ) : 0 < w x := by
  unfold w
  positivity

private lemma w_measurable : Measurable w := by
  unfold w
  fun_prop

private noncomputable def μ : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (w x)

private instance instIsFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable w volume := integrable_inv_one_add_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (w_pos x).le)]
  exact ENNReal.ofReal_lt_top

private lemma ae_μ_iff {p : ℝ → Prop} : (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ x ∂volume, p x := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp w_measurable
  rw [μ, ae_withDensity_iff hm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (w_pos x)).ne'
  · filter_upwards [h] with x hx _
    exact hx

private lemma hasTemperateGrowth_add_pi :
    Function.HasTemperateGrowth (fun x : ℝ => x + Real.pi) :=
  Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const Real.pi)

private noncomputable def shiftCLM : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ hasTemperateGrowth_add_pi
    (isometry_add_right Real.pi).antilipschitz

private lemma shiftCLM_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    shiftCLM f x = f (x + Real.pi) := rfl

private noncomputable def reflCLM : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ Function.HasTemperateGrowth.id.neg
    isometry_neg.antilipschitz

private lemma reflCLM_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    reflCLM f x = f (-x) := rfl

private abbrev E :=
  Lp ℂ 2 μ × Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)

private noncomputable def shiftAddId : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  shiftCLM + ContinuousLinearMap.id ℂ (SchwartzMap ℝ ℂ)

private noncomputable def reflSubId : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  reflCLM - ContinuousLinearMap.id ℂ (SchwartzMap ℝ ℂ)

private noncomputable def Φ₁ : SchwartzMap ℝ ℂ →L[ℂ] Lp ℂ 2 μ :=
  SchwartzMap.toLpCLM ℂ ℂ 2 μ

private noncomputable def Φ₂ : SchwartzMap ℝ ℂ →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp shiftAddId

private noncomputable def Φ₃ : SchwartzMap ℝ ℂ →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp reflSubId

private noncomputable def Φ : SchwartzMap ℝ ℂ →L[ℂ] E :=
  Φ₁.prod (Φ₂.prod Φ₃)

private lemma Φ_injective : Function.Injective Φ := by
  intro f g hfg
  have h1 : Φ₁ f = Φ₁ g := congrArg Prod.fst hfg
  have hae_μ : (f : ℝ → ℂ) =ᵐ[μ] (g : ℝ → ℂ) := by
    have hf := f.coeFn_toLp 2 μ
    have hg := g.coeFn_toLp 2 μ
    filter_upwards [hf, hg] with x hfx hgx
    rw [← hfx, ← hgx]
    exact congrArg (fun u : Lp ℂ 2 μ => u x) h1
  have hae : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) := ae_μ_iff.mp hae_μ
  ext x
  exact Continuous.ae_eq_iff_eq volume f.continuous g.continuous |>.mp hae |> fun h => congrFun h x

private noncomputable abbrev S := LinearMap.range Φ.toLinearMap

private noncomputable def eEquiv : SchwartzMap ℝ ℂ ≃ₗ[ℂ] S :=
  LinearEquiv.ofInjective Φ.toLinearMap Φ_injective

private lemma continuous_eEquiv : Continuous eEquiv :=
  Φ.continuous.subtype_mk _

private noncomputable def Φhat : UniformSpace.Completion S →L[ℂ] E :=
  S.subtypeL.extend (UniformSpace.Completion.toComplL (𝕜 := ℂ))

private lemma Φhat_coe (s : S) : Φhat (s : UniformSpace.Completion S) = (s : E) := by
  simpa [Φhat, UniformSpace.Completion.coe_toComplL] using
    ContinuousLinearMap.extend_eq S.subtypeL
      (e := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := S)))
      (by simpa [UniformSpace.Completion.coe_toComplL] using
        UniformSpace.Completion.denseRange_coe (α := S))
      (by simpa [UniformSpace.Completion.coe_toComplL] using
        UniformSpace.Completion.isUniformInducing_coe S) s

private lemma isometry_Φhat : Isometry Φhat := by
  refine Isometry.of_dist_eq fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun s t => ?_
  · exact isClosed_eq (continuous_dist.comp (Φhat.continuous.prodMap Φhat.continuous))
      (UniformSpace.Completion.uniformContinuous_extension₂ _).continuous
  · rw [Φhat_coe, Φhat_coe, UniformSpace.Completion.dist_eq]
    rfl

private noncomputable def wInv (x : ℝ) : ℂ := ((1 + x ^ 2 : ℝ) : ℂ)

private lemma wInv_hasTemperateGrowth : wInv.HasTemperateGrowth := by
  have hreal : Function.HasTemperateGrowth (fun x : ℝ => 1 + x ^ 2) :=
    (Function.HasTemperateGrowth.const (1 : ℝ)).add (Function.HasTemperateGrowth.id.pow 2)
  have hcomp : Function.HasTemperateGrowth (Complex.ofRealCLM ∘ fun x : ℝ => 1 + x ^ 2) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hreal
  exact hcomp

private noncomputable def toDist : Lp ℂ 2 μ →L[ℂ] TemperedDistribution ℝ ℂ :=
  (TemperedDistribution.smulLeftCLM ℂ wInv).comp (MeasureTheory.Lp.toTemperedDistributionCLM ℂ μ 2)

private lemma toDist_apply (u : Lp ℂ 2 μ) (φ : SchwartzMap ℝ ℂ) :
    toDist u φ = ∫ x : ℝ, φ x * u x ∂volume := by
  simp only [toDist, ContinuousLinearMap.comp_apply, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp w_measurable
  change ∫ x : ℝ, SchwartzMap.smulLeftCLM ℂ wInv φ x • u x ∂(volume.withDensity fun x => ENNReal.ofReal (w x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply wInv_hasTemperateGrowth, ENNReal.toReal_ofReal (w_pos x).le]
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [smul_eq_mul, Complex.real_smul, w, wInv]
  have hcancel : (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one]
  calc
    (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) * (((1 + x ^ 2 : ℝ) : ℂ) * φ x * u x)
      = ((((1 + x ^ 2)⁻¹ : ℝ) : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ)) * (φ x * u x) := by ring
    _ = φ x * u x := by rw [hcancel, one_mul]

private noncomputable def ι : UniformSpace.Completion S →L[ℂ] TemperedDistribution ℝ ℂ :=
  toDist.comp ((ContinuousLinearMap.fst ℂ _ _).comp Φhat)

private lemma ι_apply (b : UniformSpace.Completion S) (φ : SchwartzMap ℝ ℂ) :
    ι b φ = ∫ x : ℝ, φ x * (Φhat b).1 x ∂volume :=
  toDist_apply (Φhat b).1 φ

private lemma ι_extends (f : SchwartzMap ℝ ℂ) :
    ι ((eEquiv f : S) : UniformSpace.Completion S) =
      SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume f := by
  ext φ
  rw [ι_apply, Φhat_coe, SchwartzMap.toTemperedDistributionCLM_apply_apply volume f φ]
  have h1 : (eEquiv f : E).1 = Φ₁ f := rfl
  rw [h1]
  have hae : (Φ₁ f : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := ae_μ_iff.mp (f.coeFn_toLp 2 μ)
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  simp [hx]

private lemma locallyIntegrable_of_Lp_μ (u : Lp ℂ 2 μ) :
    LocallyIntegrable (u : ℝ → ℂ) volume := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hmem1 : MemLp (u : ℝ → ℂ) 1 μ := (Lp.memLp u).mono_exponent (by norm_num)
  have hint_μ : Integrable (fun y : ℝ => ‖u y‖) μ := (memLp_one_iff_integrable.mp hmem1).norm
  have hint_vol : Integrable (fun y : ℝ => w y * ‖u y‖) volume := by
    have h := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp w_measurable).aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hint_μ
    refine h.congr (ae_of_all _ fun y => ?_)
    simp [ENNReal.toReal_ofReal (w_pos y).le]
  let M : ℝ := 1 + (|x| + 1) ^ 2
  have hbound : ∀ y ∈ Metric.closedBall x 1, ‖u y‖ ≤ M * (w y * ‖u y‖) := by
    intro y hy
    have hy_le : |y| ≤ |x| + 1 := by
      have hdist : |y - x| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hy
      have htri := abs_add_le (y - x) x
      rw [sub_add_cancel] at htri
      linarith
    have hsq : 1 + y ^ 2 ≤ M := by
      have h1 : y ^ 2 ≤ (|x| + 1) ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
      dsimp only [M]
      linarith
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have hMw : 1 ≤ M * w y := by
      rw [w, ← div_eq_mul_inv, one_le_div hpos]
      exact hsq
    calc
      ‖u y‖ = 1 * ‖u y‖ := (one_mul _).symm
      _ ≤ (M * w y) * ‖u y‖ := mul_le_mul_of_nonneg_right hMw (norm_nonneg _)
      _ = M * (w y * ‖u y‖) := by ring
  have hmeas : AEStronglyMeasurable (u : ℝ → ℂ) (volume.restrict (Metric.closedBall x 1)) := by
    have hμ_meas := (Lp.aestronglyMeasurable u)
    have hvol_meas : AEStronglyMeasurable (u : ℝ → ℂ) volume := by
      obtain ⟨f, hf_meas, hfeq⟩ := hμ_meas
      exact ⟨f, hf_meas, ae_μ_iff.mp hfeq⟩
    exact hvol_meas.restrict
  refine Integrable.mono' ((hint_vol.const_mul M).integrableOn) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  exact hbound y hy

private lemma ae_eq_of_toDist_eq (u : Lp ℂ 2 μ) {v : ℝ → ℂ} (hv : LocallyIntegrable v volume)
    (h : ∀ φ : SchwartzMap ℝ ℂ, toDist u φ = ∫ x : ℝ, φ x * v x ∂volume) :
    (u : ℝ → ℂ) =ᵐ[volume] v := by
  have hsub : ∀ᵐ x ∂volume, (u x - v x) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrable_of_Lp_μ u).sub hv) fun g hg_smooth hg_cpt => ?_
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let φ : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
    have hφ_eq : toDist u φ = ∫ x : ℝ, φ x * v x ∂volume := h φ
    rw [toDist_apply] at hφ_eq
    have hint_u : Integrable (fun x : ℝ => φ x * u x) volume := by
      have h1 : Integrable (fun x : ℝ => g x • u x) volume :=
        (locallyIntegrable_of_Lp_μ u).integrable_smul_left_of_hasCompactSupport
          hg_smooth.continuous hg_cpt
      refine h1.congr (ae_of_all _ fun x => ?_)
      simp [φ, Complex.real_smul]
    have hint_v : Integrable (fun x : ℝ => φ x * v x) volume := by
      have h1 : Integrable (fun x : ℝ => g x • v x) volume :=
        hv.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
      refine h1.congr (ae_of_all _ fun x => ?_)
      simp [φ, Complex.real_smul]
    calc
      ∫ x : ℝ, g x • (u x - v x) ∂volume
        = ∫ x : ℝ, (φ x * u x - φ x * v x) ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            simp [φ, Complex.real_smul, mul_sub]
      _ = (∫ x : ℝ, φ x * u x ∂volume) - (∫ x : ℝ, φ x * v x ∂volume) :=
            integral_sub hint_u hint_v
      _ = 0 := sub_eq_zero.mpr hφ_eq
  filter_upwards [hsub] with x hx
  exact sub_eq_zero.mp hx

private lemma coeFn_Φ₂ (f : SchwartzMap ℝ ℂ) :
    (Φ₂ f : ℝ → ℂ) =ᵐ[volume] fun x => f (x + Real.pi) + f x := by
  filter_upwards [(shiftAddId f).coeFn_toLp 2 volume] with x hx
  exact hx

private lemma coeFn_Φ₃ (f : SchwartzMap ℝ ℂ) :
    (Φ₃ f : ℝ → ℂ) =ᵐ[volume] fun x => f (-x) - f x := by
  filter_upwards [(reflSubId f).coeFn_toLp 2 volume] with x hx
  exact hx

private lemma L2_norm_sq_eq {ν : Measure ℝ} (u : Lp ℂ 2 ν) :
    ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 ∂ν := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = inner ℂ u u := by
    simp [inner_self_eq_norm_sq_to_K]
  have h2 : inner ℂ u u = ∫ x : ℝ, inner ℂ (u x) (u x) ∂ν := L2.inner_def u u
  have h3 : (∫ x : ℝ, inner ℂ (u x) (u x) ∂ν) = ((∫ x : ℝ, ‖u x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    have h4 : ∀ x : ℝ, inner ℂ (u x) (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) :=
      fun x => by simp [inner_self_eq_norm_sq_to_K]
    simp_rw [h4]
    exact integral_ofReal
  exact Complex.ofReal_injective (h1.trans (h2.trans h3))

private lemma completion_rel (b : UniformSpace.Completion S) :
    ((Φhat b).2.1 : ℝ → ℂ) =ᵐ[volume] (fun x => (Φhat b).1 (x + Real.pi) + (Φhat b).1 x) ∧
    ((Φhat b).2.2 : ℝ → ℂ) =ᵐ[volume] (fun x => (Φhat b).1 (-x) - (Φhat b).1 x) := by
  have hf_ex : ∀ n : ℕ, ∃ f : SchwartzMap ℝ ℂ,
      dist (Φ (f)) (Φhat b) < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hmem : b ∈ closure (Set.range ((↑) : S → UniformSpace.Completion S)) := by
      rw [UniformSpace.Completion.denseRange_coe.closure_eq]
      trivial
    obtain ⟨y, ⟨s, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ((n : ℝ) + 1)⁻¹ (by positivity)
    refine ⟨eEquiv.symm s, ?_⟩
    rw [dist_comm] at hdist
    have hEq : Φ (eEquiv.symm s) = Φhat (s : UniformSpace.Completion S) := by
      rw [Φhat_coe]
      exact congrArg Subtype.val (eEquiv.apply_symm_apply s)
    rwa [hEq, isometry_Φhat.dist_eq]
  choose fSeq hfSeq using hf_ex
  have hΦ_tend : Tendsto (fun n => Φ (fSeq n)) atTop (𝓝 (Φhat b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ((n : ℝ) + 1)⁻¹ < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      rw [inv_lt_comm₀ hpos hε]
      linarith
    exact (hfSeq n).trans h1
  have h1_tend : Tendsto (fun n => Φ₁ (fSeq n)) atTop (𝓝 (Φhat b).1) :=
    continuous_fst.continuousAt.tendsto.comp hΦ_tend
  have h2_tend : Tendsto (fun n => Φ₂ (fSeq n)) atTop (𝓝 (Φhat b).2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hΦ_tend
  have h3_tend : Tendsto (fun n => Φ₃ (fSeq n)) atTop (𝓝 (Φhat b).2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hΦ_tend
  have h1_inm : TendstoInMeasure μ (fun n => (Φ₁ (fSeq n) : ℝ → ℂ)) atTop ((Φhat b).1 : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp h1_tend
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := h1_inm.exists_seq_tendsto_ae
  have h2_inm : TendstoInMeasure volume
      (fun k => (Φ₂ (fSeq (ns₁ k)) : ℝ → ℂ)) atTop ((Φhat b).2.1 : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp (h2_tend.comp hns₁_mono.tendsto_atTop)
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := h2_inm.exists_seq_tendsto_ae
  have h3_inm : TendstoInMeasure volume
      (fun k => (Φ₃ (fSeq (ns₁ (ns₂ k))) : ℝ → ℂ)) atTop ((Φhat b).2.2 : ℝ → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp
      ((h3_tend.comp hns₁_mono.tendsto_atTop).comp hns₂_mono.tendsto_atTop)
  obtain ⟨ns₃, hns₃_mono, hns₃_ae⟩ := h3_inm.exists_seq_tendsto_ae
  let seq : ℕ → SchwartzMap ℝ ℂ := fun k => fSeq (ns₁ (ns₂ (ns₃ k)))
  have h_ae1 : ∀ᵐ x ∂volume, Tendsto (fun k => seq k x) atTop (𝓝 ((Φhat b).1 x)) := by
    have hcoe : ∀ k, (Φ₁ (seq k) : ℝ → ℂ) =ᵐ[volume] (seq k : ℝ → ℂ) :=
      fun k => ae_μ_iff.mp ((seq k).coeFn_toLp 2 μ)
    filter_upwards [ae_μ_iff.mp hns₁_ae, ae_all_iff.mpr hcoe] with x hx hcx
    have hsub := hx.comp (hns₂_mono.comp hns₃_mono).tendsto_atTop
    exact hsub.congr fun k => hcx k
  have h_ae2 : ∀ᵐ x ∂volume,
      Tendsto (fun k => seq k (x + Real.pi) + seq k x) atTop (𝓝 ((Φhat b).2.1 x)) := by
    filter_upwards [hns₂_ae, ae_all_iff.mpr fun k => coeFn_Φ₂ (seq k)] with x hx hcx
    have hsub := hx.comp hns₃_mono.tendsto_atTop
    exact hsub.congr fun k => hcx k
  have h_ae3 : ∀ᵐ x ∂volume,
      Tendsto (fun k => seq k (-x) - seq k x) atTop (𝓝 ((Φhat b).2.2 x)) := by
    filter_upwards [hns₃_ae, ae_all_iff.mpr fun k => coeFn_Φ₃ (seq k)] with x hx hcx
    exact hx.congr fun k => hcx k
  have h_ae1_shift : ∀ᵐ x ∂volume,
      Tendsto (fun k => seq k (x + Real.pi)) atTop (𝓝 ((Φhat b).1 (x + Real.pi))) :=
    (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving.ae h_ae1
  have h_ae1_neg : ∀ᵐ x ∂volume,
      Tendsto (fun k => seq k (-x)) atTop (𝓝 ((Φhat b).1 (-x))) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h_ae1
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae1, h_ae1_shift, h_ae2] with x hx1 hxs hx2
    exact tendsto_nhds_unique hx2 (hxs.add hx1)
  · filter_upwards [h_ae1, h_ae1_neg, h_ae3] with x hx1 hxn hx3
    exact tendsto_nhds_unique hx3 (hxn.sub hx1)

private lemma ι_injective : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hu0 : ((Φhat b).1 : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
    refine ae_eq_of_toDist_eq (Φhat b).1 locallyIntegrable_zero fun φ => ?_
    have h0 : ι b φ = 0 := by rw [hb]; rfl
    rw [toDist_apply]
    simpa [ι_apply] using h0
  obtain ⟨hg, hh⟩ := completion_rel b
  have hu_shift : (fun x : ℝ => (Φhat b).1 (x + Real.pi)) =ᵐ[volume] 0 :=
    (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving.ae hu0
  have hu_neg : (fun x : ℝ => (Φhat b).1 (-x)) =ᵐ[volume] 0 :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hu0
  have h1 : (Φhat b).1 = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ae_μ_iff.mpr hu0
  have h2 : (Φhat b).2.1 = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hg, hu0, hu_shift] with x hxg hx0 hxs
    simp [hxg, hx0, hxs]
  have h3 : (Φhat b).2.2 = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hh, hu0, hu_neg] with x hxh hx0 hxn
    simp [hxh, hx0, hxn]
  apply isometry_Φhat.injective
  rw [map_zero]
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma not_isExpDistribution (r : ℝ) (b : UniformSpace.Completion S) :
    ¬ IsExpDistribution r (ι b) := by
  intro hexp
  let expFn : ℝ → ℂ := fun x => Complex.exp (Complex.I * ↑r * ↑x)
  have hexp_loc : LocallyIntegrable expFn volume := by
    have hcont : Continuous expFn := by unfold expFn; fun_prop
    exact hcont.locallyIntegrable
  have hu_eq : ((Φhat b).1 : ℝ → ℂ) =ᵐ[volume] expFn :=
    ae_eq_of_toDist_eq (Φhat b).1 hexp_loc fun φ => hexp φ
  obtain ⟨hg, hh⟩ := completion_rel b
  have hu_shift : (fun x : ℝ => (Φhat b).1 (x + Real.pi)) =ᵐ[volume]
      (fun x : ℝ => expFn (x + Real.pi)) :=
    (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving.ae hu_eq
  have hu_neg : (fun x : ℝ => (Φhat b).1 (-x)) =ᵐ[volume] (fun x : ℝ => expFn (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hu_eq
  by_cases hc : Complex.exp (Complex.I * ↑r * ↑Real.pi) + 1 ≠ 0
  · have hg_norm : (fun x : ℝ => ‖(Φhat b).2.1 x‖ ^ 2) =ᵐ[volume]
        (fun _ : ℝ => ‖Complex.exp (Complex.I * ↑r * ↑Real.pi) + 1‖ ^ 2) := by
      filter_upwards [hg, hu_eq, hu_shift] with x hxg hxu hxs
      rw [hxg, hxs, hxu]
      have hfactor : expFn (x + Real.pi) + expFn x =
          (Complex.exp (Complex.I * ↑r * ↑Real.pi) + 1) * expFn x := by
        dsimp only [expFn]
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      have hnorm1 : ‖expFn x‖ = 1 := by
        dsimp only [expFn]
        rw [show Complex.I * ↑r * ↑x = ↑(r * x) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (r * x)
      rw [hfactor, norm_mul, hnorm1, mul_one]
    have hg_int : Integrable (fun x : ℝ => ‖(Φhat b).2.1 x‖ ^ 2) volume :=
      (Lp.memLp (Φhat b).2.1).norm.integrable_sq
    have hconst_int :
        Integrable (fun _ : ℝ => ‖Complex.exp (Complex.I * ↑r * ↑Real.pi) + 1‖ ^ 2) volume :=
      hg_int.congr hg_norm
    rw [integrable_const_iff] at hconst_int
    rcases hconst_int with h0 | hfin
    · exact hc (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · have hlt := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at hlt
      exact lt_irrefl _ hlt
  · push Not at hc
    have hr : r ≠ 0 := by
      intro h0
      rw [h0] at hc
      norm_num at hc
    have hh_norm : (fun x : ℝ => ‖(Φhat b).2.2 x‖ ^ 2) =ᵐ[volume]
        (fun x : ℝ => 4 * Real.sin (r * x) ^ 2) := by
      filter_upwards [hh, hu_eq, hu_neg] with x hxh hxu hxn
      rw [hxh, hxn, hxu]
      have hsin : expFn (-x) - expFn x = -2 * Complex.I * ↑(Real.sin (r * x)) := by
        dsimp only [expFn]
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : Complex.I * ↑r * ↑(-x) = -(↑(r * x) : ℂ) * Complex.I := by push_cast; ring
        have h2 : Complex.I * ↑r * ↑x = (↑(r * x) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination
          (Complex.exp (-(↑(r * x) : ℂ) * Complex.I) - Complex.exp ((↑(r * x) : ℂ) * Complex.I)) * hI2
      rw [hsin, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2I : ‖(-2 : ℂ)‖ * ‖Complex.I‖ = 2 := by simp
      rw [h2I, mul_pow, sq_abs]
      ring
    have hh_int : Integrable (fun x : ℝ => 4 * Real.sin (r * x) ^ 2) volume :=
      ((Lp.memLp (Φhat b).2.2).norm.integrable_sq).congr hh_norm
    let s : ℝ := Real.pi / (2 * r)
    have hh_shift : Integrable (fun x : ℝ => 4 * Real.sin (r * (x + s)) ^ 2) volume :=
      hh_int.comp_add_right s
    have hsum : Integrable (fun _ : ℝ => (4 : ℝ)) volume := by
      refine (hh_int.add hh_shift).congr (ae_of_all _ fun x => ?_)
      have harg : r * (x + s) = r * x + Real.pi / 2 := by
        dsimp only [s]
        field_simp [hr]
      dsimp only [Pi.add_apply]
      rw [harg, Real.sin_add_pi_div_two]
      linarith [Real.sin_sq_add_cos_sq (r * x)]
    rw [integrable_const_iff] at hsum
    rcases hsum with h0 | hfin
    · norm_num at h0
    · have hlt := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at hlt
      exact lt_irrefl _ hlt

private lemma exists_periodic_in_range :
    ∃ b : UniformSpace.Completion S, ι b ≠ 0 ∧ IsPeriodicDistribution (ι b) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ_deriv_cont : Continuous (deriv χ) :=
    (χ.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    hχ_deriv_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hderiv_le : ∀ t : ℝ, ‖deriv χ t‖ ≤ M := by
    intro t
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · exact (hM₀ t ht).trans (le_max_left _ _)
    · have hzero : deriv χ t = 0 := by
        have hopen : IsOpen (Metric.closedBall (0 : ℝ) 2)ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have heq : (χ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
          filter_upwards [hopen.mem_nhds ht] with y hy
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
          exact χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hy.le)
        simpa using heq.deriv_eq
      rw [hzero, norm_zero]
      exact hM_nonneg
  have hχ_lip : ∀ s t : ℝ, ‖χ s - χ t‖ ≤ M * ‖s - t‖ := fun s t =>
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (χ.contDiff (n := 1)).differentiable (by simp) x)
      (fun x _ => hderiv_le x) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  let raw (n : ℕ) (x : ℝ) : ℂ := ((χ (x / ((n : ℝ) + 1)) * Real.cos x : ℝ) : ℂ)
  have hraw_smooth : ∀ n, ContDiff ℝ ∞ (raw n) := fun n => by
    unfold raw
    have hχc : ContDiff ℝ ∞ (fun x : ℝ => χ (x / ((n : ℝ) + 1))) :=
      χ.contDiff.comp (contDiff_id.div_const _)
    have hcos : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
    exact Complex.ofRealCLM.contDiff.comp (hχc.mul hcos)
  have hraw_cpt : ∀ n, HasCompactSupport (raw n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (2 * ((n : ℝ) + 1))) fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hlt
    push Not at hlt
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : 2 ≤ |x / ((n : ℝ) + 1)| := by
      rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
      linarith
    have h0 : χ (x / ((n : ℝ) + 1)) = 0 :=
      χ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hdiv)
    exact hx (by simp [raw, h0])
  let φSeq : ℕ → SchwartzMap ℝ ℂ := fun n => (hraw_cpt n).toSchwartzMap (hraw_smooth n)
  let cosFn : ℝ → ℂ := fun x => (Real.cos x : ℂ)
  have hcos_mem : MemLp cosFn 2 μ := by
    refine MemLp.of_bound (by unfold cosFn; fun_prop) 1 (ae_of_all _ fun x => ?_)
    change ‖(Real.cos x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  let cosL2 : Lp ℂ 2 μ := hcos_mem.toLp cosFn
  have h1_tend : Tendsto (fun n => Φ₁ (φSeq n)) atTop (𝓝 cosL2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n => ∫ x : ℝ, ‖φSeq n x - cosFn x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
        (fun n => by
          have h1 : Continuous fun x : ℝ => ‖φSeq n x - cosFn x‖ ^ 2 := by
            have hc1 : Continuous (φSeq n) := (φSeq n).continuous
            have hc2 : Continuous cosFn := by unfold cosFn; fun_prop
            fun_prop
          exact h1.aestronglyMeasurable)
        (integrable_const 4)
        (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle1 : ‖φSeq n x‖ ≤ 1 := by
          change ‖((χ (x / ((n : ℝ) + 1)) * Real.cos x : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg]
          exact mul_le_one₀ χ.le_one (abs_nonneg _) (Real.abs_cos_le_one x)
        have hle2 : ‖cosFn x‖ ≤ 1 := by
          change ‖(Real.cos x : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one x
        have hle : ‖φSeq n x - cosFn x‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        nlinarith [norm_nonneg (φSeq n x - cosFn x)]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        filter_upwards [eventually_ge_atTop N] with n hn
        have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : |x / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_div, abs_of_pos hR, div_le_one hR]
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hχ1 : χ (x / ((n : ℝ) + 1)) = 1 :=
          χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hle)
        change 0 = ‖((χ (x / ((n : ℝ) + 1)) * Real.cos x : ℝ) : ℂ) - (Real.cos x : ℂ)‖ ^ 2
        simp [hχ1]
    have hnorm_eq : ∀ n, ‖Φ₁ (φSeq n) - cosL2‖ = Real.sqrt (∫ x : ℝ, ‖φSeq n x - cosFn x‖ ^ 2 ∂μ) := by
      intro n
      have hae : ((Φ₁ (φSeq n) - cosL2 : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] (fun x => φSeq n x - cosFn x) := by
        filter_upwards [Lp.coeFn_sub (Φ₁ (φSeq n)) cosL2, (φSeq n).coeFn_toLp 2 μ,
          hcos_mem.coeFn_toLp] with x hsub hφ hcos
        rw [hsub, Pi.sub_apply]
        change ((φSeq n).toLp 2 μ : ℝ → ℂ) x - (hcos_mem.toLp cosFn : ℝ → ℂ) x = _
        rw [hφ, hcos]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (integral_nonneg fun _ => sq_nonneg _) (norm_nonneg _),
        L2_norm_sq_eq]
      exact integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    simp_rw [hnorm_eq]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have h2_tend : Tendsto (fun n => Φ₂ (φSeq n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hsq_tend : Tendsto (fun n => ∫ x : ℝ, ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 ∂volume)
        atTop (𝓝 0) := by
      have hbound_int : ∀ n, ∫ x : ℝ, ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 ∂volume ≤
          (4 * ((n : ℝ) + 1) + 2 * Real.pi) * (M * Real.pi / ((n : ℝ) + 1)) ^ 2 := by
        intro n
        let R : ℝ := (n : ℝ) + 1
        have hR : 0 < R := by positivity
        let K : Set ℝ := Set.Icc (-(2 * R + Real.pi)) (2 * R + Real.pi)
        have hsupp : ∀ x, x ∉ K → ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 = 0 := by
          intro x hx
          have hbig : 2 * R + Real.pi < |x| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with h | h
            · rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
            · rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith
          have h1 : 2 ≤ |x / R| := by
            rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
            linarith [Real.pi_pos]
          have h2 : 2 ≤ |(x + Real.pi) / R| := by
            rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
            have htri : |x| - Real.pi ≤ |x + Real.pi| := by
              have := abs_add_le (x + Real.pi) (-Real.pi)
              simp only [add_neg_cancel_right, abs_neg, abs_of_pos Real.pi_pos] at this
              linarith
            linarith
          have hz1 : χ (x / R) = 0 :=
            χ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact h1)
          have hz2 : χ ((x + Real.pi) / R) = 0 :=
            χ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact h2)
          change ‖((χ ((x + Real.pi) / R) * Real.cos (x + Real.pi) : ℝ) : ℂ) +
              ((χ (x / R) * Real.cos x : ℝ) : ℂ)‖ ^ 2 = 0
          simp [hz1, hz2]
        have hpt : ∀ x : ℝ, ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 ≤
            K.indicator (fun _ => (M * Real.pi / R) ^ 2) x := by
          intro x
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]
            have hdiff : ‖φSeq n (x + Real.pi) + φSeq n x‖ ≤ M * Real.pi / R := by
              change ‖((χ ((x + Real.pi) / R) * Real.cos (x + Real.pi) : ℝ) : ℂ) +
                  ((χ (x / R) * Real.cos x : ℝ) : ℂ)‖ ≤ M * Real.pi / R
              rw [Real.cos_add_pi, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
              have hfac : χ ((x + Real.pi) / R) * -Real.cos x + χ (x / R) * Real.cos x =
                  (χ (x / R) - χ ((x + Real.pi) / R)) * Real.cos x := by ring
              rw [hfac, abs_mul]
              have hlip := hχ_lip (x / R) ((x + Real.pi) / R)
              have hsub : x / R - (x + Real.pi) / R = -(Real.pi / R) := by
                field_simp [hR.ne']
                ring
              rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
                abs_of_pos (div_pos Real.pi_pos hR)] at hlip
              calc
                |χ (x / R) - χ ((x + Real.pi) / R)| * |Real.cos x|
                  ≤ (M * (Real.pi / R)) * 1 :=
                    mul_le_mul hlip (Real.abs_cos_le_one x) (abs_nonneg _)
                      (mul_nonneg hM_nonneg (div_pos Real.pi_pos hR).le)
                _ = M * Real.pi / R := by ring
            exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
          · rw [Set.indicator_of_notMem hx, hsupp x hx]
        have hint_lhs : Integrable (fun x : ℝ => ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2) volume :=
          (shiftAddId (φSeq n)).memLp 2 volume |>.norm.integrable_sq
        have hint_rhs : Integrable (K.indicator fun _ : ℝ => (M * Real.pi / R) ^ 2) volume :=
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Icc
        calc
          ∫ x : ℝ, ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 ∂volume
            ≤ ∫ x : ℝ, K.indicator (fun _ => (M * Real.pi / R) ^ 2) x ∂volume :=
              integral_mono hint_lhs hint_rhs hpt
          _ = (volume K).toReal * (M * Real.pi / R) ^ 2 := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                Measure.real]
          _ = (4 * R + 2 * Real.pi) * (M * Real.pi / R) ^ 2 := by
              rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
      have htop_tend : Tendsto (fun n : ℕ =>
          (4 * ((n : ℝ) + 1) + 2 * Real.pi) * (M * Real.pi / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ n : ℕ,
            (4 * ((n : ℝ) + 1) + 2 * Real.pi) * (M * Real.pi / ((n : ℝ) + 1)) ^ 2 =
            4 * (M * Real.pi) ^ 2 * ((n : ℝ) + 1)⁻¹ +
            2 * Real.pi * (M * Real.pi) ^ 2 * (((n : ℝ) + 1)⁻¹) ^ 2 := by
          intro n
          have hR : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hR]
        simp_rw [hrew]
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := hinv.const_mul (4 * (M * Real.pi) ^ 2)
        have h2 := (hinv.pow 2).const_mul (2 * Real.pi * (M * Real.pi) ^ 2)
        simpa using h1.add h2
      exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hbound_int htop_tend
    have hnorm_eq : ∀ n, ‖Φ₂ (φSeq n)‖ =
        Real.sqrt (∫ x : ℝ, ‖φSeq n (x + Real.pi) + φSeq n x‖ ^ 2 ∂volume) := by
      intro n
      symm
      rw [Real.sqrt_eq_iff_eq_sq (integral_nonneg fun _ => sq_nonneg _) (norm_nonneg _),
        L2_norm_sq_eq]
      exact integral_congr_ae (by filter_upwards [coeFn_Φ₂ (φSeq n)] with x hx; rw [hx])
    simp_rw [hnorm_eq]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have h3_zero : ∀ n, Φ₃ (φSeq n) = 0 := by
    intro n
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [coeFn_Φ₃ (φSeq n)] with x hx
    rw [hx]
    change ((χ (-x / ((n : ℝ) + 1)) * Real.cos (-x) : ℝ) : ℂ) -
        ((χ (x / ((n : ℝ) + 1)) * Real.cos x : ℝ) : ℂ) = 0
    rw [neg_div, χ.neg, Real.cos_neg, sub_self]
  have hΦ_tend : Tendsto (fun n => Φ (φSeq n)) atTop (𝓝 (cosL2, (0, 0))) :=
    h1_tend.prodMk_nhds (h2_tend.prodMk_nhds (by simp [h3_zero]))
  have hcauchy_E : CauchySeq (fun n => Φ (φSeq n)) := hΦ_tend.cauchySeq
  have hcauchy_B : CauchySeq (fun n => ((eEquiv (φSeq n) : S) : UniformSpace.Completion S)) := by
    rw [Metric.cauchySeq_iff] at hcauchy_E ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_E ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rwa [← isometry_Φhat.dist_eq, Φhat_coe, Φhat_coe]
  obtain ⟨b, hb_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_B
  have hΦhat_b : Φhat b = (cosL2, (0, 0)) := by
    have h1 : Tendsto (fun n => Φhat ((eEquiv (φSeq n) : S) : UniformSpace.Completion S))
        atTop (𝓝 (Φhat b)) := (Φhat.continuous.tendsto b).comp hb_tend
    have h2 : Tendsto (fun n => Φhat ((eEquiv (φSeq n) : S) : UniformSpace.Completion S))
        atTop (𝓝 (cosL2, (0, 0))) := hΦ_tend.congr fun n => (Φhat_coe (eEquiv (φSeq n))).symm
    exact tendsto_nhds_unique h1 h2
  have hιb_apply : ∀ φ : SchwartzMap ℝ ℂ, ι b φ = ∫ x : ℝ, φ x * (Real.cos x : ℂ) ∂volume := by
    intro φ
    rw [ι_apply, hΦhat_b]
    refine integral_congr_ae ?_
    filter_upwards [ae_μ_iff.mp hcos_mem.coeFn_toLp] with x hx
    dsimp only [cosL2]
    rw [hx]
  refine ⟨b, ?_, ?_⟩
  · intro hb0
    have hae : (cosFn : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
      have hae1 : (cosL2 : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
        refine ae_eq_of_toDist_eq cosL2 locallyIntegrable_zero fun φ => ?_
        have h0 : ι b φ = 0 := by rw [hb0]; rfl
        have h1 : toDist cosL2 φ = ι b φ := by
          rw [ι_apply, hΦhat_b, toDist_apply]
        simpa [h1] using h0
      have hcos_ae : (cosL2 : ℝ → ℂ) =ᵐ[volume] cosFn := ae_μ_iff.mp hcos_mem.coeFn_toLp
      exact Filter.EventuallyEq.trans hcos_ae.symm hae1
    have hcont : Continuous cosFn := by unfold cosFn; fun_prop
    have heq := (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae
    have h0 := congrFun heq 0
    dsimp only [cosFn] at h0
    rw [Real.cos_zero, Complex.ofReal_one] at h0
    exact one_ne_zero h0
  · refine ⟨2 * Real.pi, by positivity, fun φ ψ hψ => ?_⟩
    rw [hιb_apply ψ, hιb_apply φ]
    calc
      ∫ x : ℝ, ψ x * (Real.cos x : ℂ) ∂volume
        = ∫ x : ℝ, φ (x - 2 * Real.pi) * (Real.cos (x - 2 * Real.pi) : ℂ) ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only
            rw [hψ x, Real.cos_sub_two_pi]
      _ = ∫ x : ℝ, φ x * (Real.cos x : ℂ) ∂volume :=
            integral_sub_right_eq_self (fun x => φ x * (Real.cos x : ℂ)) (2 * Real.pi)

end OMA.S_mo_492638_Proof

open OMA.S_mo_492638_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_492638.main :=
  ⟨S, inferInstance, inferInstance, eEquiv, ι,
    continuous_eEquiv, ι_injective, ι_extends,
    exists_periodic_in_range, not_isExpDistribution⟩
