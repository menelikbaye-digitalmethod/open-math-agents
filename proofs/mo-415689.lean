import OMAStatements.S_mo_415689
import Mathlib

open MeasureTheory Set
open scoped ComplexConjugate

namespace OMA.Proof_mo_415689

private noncomputable abbrev μ : Measure ℝ := OMA.S_mo_415689.unitMeasure
private noncomputable abbrev H := OMA.S_mo_415689.L2Unit

private lemma unitMeasure_univ : μ Set.univ = 1 := by
  simp [μ, OMA.S_mo_415689.unitMeasure, Real.volume_Icc]

private instance : IsProbabilityMeasure μ := ⟨unitMeasure_univ⟩

private lemma integrable_of_L2 (f : H) : Integrable (f : ℝ → ℂ) μ :=
  (Lp.memLp f).integrable one_le_two

private lemma integral_norm_le_norm (f : H) : ∫ t, ‖(f : ℝ → ℂ) t‖ ∂μ ≤ ‖f‖ := by
  have h12 : eLpNorm (f : ℝ → ℂ) 1 μ ≤ eLpNorm (f : ℝ → ℂ) 2 μ := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := (f : ℝ → ℂ)) one_le_two
      (Lp.aestronglyMeasurable f)
    simpa [unitMeasure_univ] using h
  have hfin : eLpNorm (f : ℝ → ℂ) 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
  have htoReal : (eLpNorm (f : ℝ → ℂ) 1 μ).toReal ≤ (eLpNorm (f : ℝ → ℂ) 2 μ).toReal :=
    ENNReal.toReal_mono hfin h12
  have h1 : (eLpNorm (f : ℝ → ℂ) 1 μ).toReal = ∫ t, ‖(f : ℝ → ℂ) t‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact (integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)).symm
  rw [← h1]
  simpa [Lp.norm_def] using htoReal

private lemma intervalIntegrable_of_L2 (f : H) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (f : ℝ → ℂ) volume a b := by
  have hfi : IntegrableOn (f : ℝ → ℂ) (Icc (0 : ℝ) 1) volume := integrable_of_L2 f
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha hb
  exact (hfi.mono_set hsub).intervalIntegrable

private noncomputable def volterraFun (f : H) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, (f : ℝ → ℂ) t

private lemma norm_volterraFun_le (f : H) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖volterraFun f x‖ ≤ ‖f‖ := by
  rw [volterraFun, intervalIntegral.integral_of_le hx.1]
  calc
    ‖∫ t in Ioc (0 : ℝ) x, (f : ℝ → ℂ) t‖
        ≤ ∫ t in Ioc (0 : ℝ) x, ‖(f : ℝ → ℂ) t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖(f : ℝ → ℂ) t‖ := by
        apply setIntegral_mono_set (integrable_of_L2 f).norm
        · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
        · exact Filter.Eventually.of_forall (fun t ht => ⟨le_of_lt ht.1, ht.2.trans hx.2⟩)
    _ = ∫ t, ‖(f : ℝ → ℂ) t‖ ∂μ := rfl
    _ ≤ ‖f‖ := integral_norm_le_norm f

private lemma memLp_volterraFun (f : H) : MemLp (volterraFun f) 2 μ := by
  have hcont : ContinuousOn (volterraFun f) (Icc (0 : ℝ) 1) := by
    have hint : IntegrableOn (f : ℝ → ℂ) (uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact integrable_of_L2 f
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le zero_le_one] at hc
    exact hc
  have hmeas : AEStronglyMeasurable (volterraFun f) μ :=
    hcont.aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ᵐ x ∂μ, ‖volterraFun f x‖ ≤ ‖f‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact norm_volterraFun_le f hx
  exact MemLp.of_bound hmeas ‖f‖ hbound

private lemma norm_toLp_volterraFun_le (f : H) :
    ‖(memLp_volterraFun f).toLp (volterraFun f)‖ ≤ ‖f‖ := by
  have hbound : ∀ᵐ x ∂μ, ‖volterraFun f x‖ ≤ ‖f‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact norm_volterraFun_le f hx
  have hle : eLpNorm (volterraFun f) 2 μ ≤
      (μ Set.univ) ^ ((2 : ENNReal).toReal)⁻¹ * ENNReal.ofReal ‖f‖ :=
    eLpNorm_le_of_ae_bound hbound
  rw [unitMeasure_univ] at hle
  simp only [ENNReal.one_rpow, one_mul] at hle
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_volterraFun f))]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa [ENNReal.toReal_ofReal (norm_nonneg f)] using hto

private lemma intervalIntegral_congr_ae_unit {f g : ℝ → ℂ} (hfg : f =ᵐ[μ] g)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ha hb)
  have hle : volume.restrict (uIoc a b) ≤ μ := Measure.restrict_mono hsub le_rfl
  have hfg' : f =ᵐ[volume.restrict (uIoc a b)] g := Measure.ae_le_iff_absolutelyContinuous.mpr
    (Measure.absolutelyContinuous_of_le hle) hfg
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc] at hfg'
  exact hfg'

private noncomputable def volterraLM : H →ₗ[ℂ] H where
  toFun f := (memLp_volterraFun f).toLp (volterraFun f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_volterraFun (f + g)),
      MemLp.coeFn_toLp (memLp_volterraFun f),
      MemLp.coeFn_toLp (memLp_volterraFun g),
      Lp.coeFn_add ((memLp_volterraFun f).toLp (volterraFun f))
        ((memLp_volterraFun g).toLp (volterraFun g)),
      ae_restrict_mem measurableSet_Icc] with x hfg hf hg hadd hx
    rw [hfg, hadd, Pi.add_apply, hf, hg, volterraFun, volterraFun, volterraFun]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [intervalIntegral_congr_ae_unit (Lp.coeFn_add f g) h0 hx]
    exact intervalIntegral.integral_add (intervalIntegrable_of_L2 f h0 hx)
      (intervalIntegrable_of_L2 g h0 hx)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_volterraFun (c • f)),
      MemLp.coeFn_toLp (memLp_volterraFun f),
      Lp.coeFn_smul c ((memLp_volterraFun f).toLp (volterraFun f)),
      ae_restrict_mem measurableSet_Icc] with x hcf hf hsmul hx
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, volterraFun, volterraFun]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [intervalIntegral_congr_ae_unit (Lp.coeFn_smul c f) h0 hx]
    exact intervalIntegral.integral_smul c _

private noncomputable def volterraOp : H →L[ℂ] H :=
  volterraLM.mkContinuous 1 (fun f => by rw [one_mul]; exact norm_toLp_volterraFun_le f)

private lemma exists_volterra : ∃ V : H →L[ℂ] H, OMA.S_mo_415689.IsVolterra V := by
  refine ⟨volterraOp, fun f => ?_⟩
  exact MemLp.coeFn_toLp (memLp_volterraFun f)

private def σ (x : ℝ) : ℝ := 1 - x

private lemma σ_preimage_Icc : σ ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, σ]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma measurePreserving_σ : MeasurePreserving σ μ μ := by
  have hmp : MeasurePreserving σ volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hres := hmp.restrict_preimage (s := Icc (0 : ℝ) 1) measurableSet_Icc
  simpa [μ, OMA.S_mo_415689.unitMeasure, σ_preimage_Icc] using hres

private noncomputable def reflLI : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ σ measurePreserving_σ

private noncomputable def reflOp : H →L[ℂ] H :=
  reflLI.toContinuousLinearMap

private lemma reflOp_ne_zero : reflOp ≠ 0 := by
  intro h0
  let oneH : H := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  have hnorm1 : ‖oneH‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp
  have hnorm_map : ‖reflOp oneH‖ = ‖oneH‖ := reflLI.norm_map oneH
  have hzero : reflOp oneH = 0 := by simp [h0]
  rw [hzero, norm_zero, hnorm1] at hnorm_map
  exact zero_ne_one hnorm_map

private lemma reflOp_involutive (f : H) : reflOp (reflOp f) = f := by
  apply Lp.ext
  have h1 : (reflOp (reflOp f) : ℝ → ℂ) =ᵐ[μ] (reflOp f : ℝ → ℂ) ∘ σ :=
    Lp.coeFn_compMeasurePreserving (reflOp f) measurePreserving_σ
  have h2 : (reflOp f : ℝ → ℂ) =ᵐ[μ] (f : ℝ → ℂ) ∘ σ :=
    Lp.coeFn_compMeasurePreserving f measurePreserving_σ
  have h3 : ((reflOp f : ℝ → ℂ) ∘ σ) =ᵐ[μ] ((f : ℝ → ℂ) ∘ σ) ∘ σ :=
    measurePreserving_σ.quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3] with x hx1 hx3
  rw [hx1, hx3]
  simp [Function.comp, σ]

private lemma inner_reflOp_left (a b : H) : inner ℂ (reflOp a) b = inner ℂ a (reflOp b) := by
  calc
    inner ℂ (reflOp a) b = inner ℂ (reflOp a) (reflOp (reflOp b)) := by rw [reflOp_involutive]
    _ = inner ℂ a (reflOp b) := reflLI.inner_map_map a (reflOp b)

private lemma volterra_refl_ae_eq {V : H →L[ℂ] H} (hV : OMA.S_mo_415689.IsVolterra V) (f : H) :
    (V (reflOp f) : ℝ → ℂ) =ᵐ[μ]
      fun x => ∫ u, (if 1 ≤ x + u then (f : ℝ → ℂ) u else 0) ∂μ := by
  filter_upwards [hV (reflOp f), ae_restrict_mem measurableSet_Icc] with x hx hxIcc
  rw [hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcomp : (reflOp f : ℝ → ℂ) =ᵐ[μ] fun t => (f : ℝ → ℂ) (1 - t) :=
    Lp.coeFn_compMeasurePreserving f measurePreserving_σ
  rw [intervalIntegral_congr_ae_unit hcomp h0 hxIcc]
  rw [intervalIntegral.integral_comp_sub_left (fun t => (f : ℝ → ℂ) t) 1]
  rw [sub_zero]
  have hle : 1 - x ≤ 1 := by linarith [hxIcc.1]
  rw [intervalIntegral.integral_of_le hle]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsub : Icc (1 - x) 1 ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith [hxIcc.2, hu.1], hu.2⟩
  rw [← Measure.restrict_restrict_of_subset hsub]
  change ∫ u in Icc (1 - x) 1, (f : ℝ → ℂ) u ∂μ = _
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  by_cases h : 1 ≤ x + u
  · have hu' : u ∈ Icc (1 - x) 1 := ⟨by linarith, hu.2⟩
    simp [Set.indicator_of_mem hu', h]
  · have hu' : u ∉ Icc (1 - x) 1 := fun hmem => h (by linarith [hmem.1])
    simp [Set.indicator_of_notMem hu', h]

private lemma inner_volterra_refl_symm {V : H →L[ℂ] H} (hV : OMA.S_mo_415689.IsVolterra V)
    (f g : H) : inner ℂ g (V (reflOp f)) = inner ℂ (V (reflOp g)) f := by
  let S : Set (ℝ × ℝ) := {p | 1 ≤ p.1 + p.2}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_fst.add continuous_snd)).measurableSet
  have hgconj : Integrable (fun x => conj ((g : ℝ → ℂ) x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_of_L2 g)
  have hprod : Integrable (fun p : ℝ × ℝ => conj ((g : ℝ → ℂ) p.1) * (f : ℝ → ℂ) p.2) (μ.prod μ) :=
    hgconj.mul_prod (integrable_of_L2 f)
  have hK : Integrable (S.indicator (fun p : ℝ × ℝ => conj ((g : ℝ → ℂ) p.1) * (f : ℝ → ℂ) p.2))
      (μ.prod μ) := hprod.indicator hS
  have hL : inner ℂ g (V (reflOp f)) =
      ∫ x, ∫ u, S.indicator (fun p : ℝ × ℝ => conj ((g : ℝ → ℂ) p.1) * (f : ℝ → ℂ) p.2) (x, u) ∂μ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [volterra_refl_ae_eq hV f] with x hx
    rw [hx, RCLike.inner_apply', ← integral_const_mul]
    congr 1
    ext u
    by_cases h : 1 ≤ x + u
    · have hm : (x, u) ∈ S := h
      simp [Set.indicator_of_mem hm, h]
    · have hm : (x, u) ∉ S := h
      simp [Set.indicator_of_notMem hm, h]
  have hR : inner ℂ (V (reflOp g)) f =
      ∫ u, ∫ x, S.indicator (fun p : ℝ × ℝ => conj ((g : ℝ → ℂ) p.1) * (f : ℝ → ℂ) p.2) (x, u) ∂μ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [volterra_refl_ae_eq hV g] with u hu
    rw [hu, RCLike.inner_apply', ← integral_conj, ← integral_mul_const]
    congr 1
    ext x
    by_cases h : 1 ≤ x + u
    · have hm : (x, u) ∈ S := h
      have h' : 1 ≤ u + x := by linarith
      simp [Set.indicator_of_mem hm, h']
    · have hm : (x, u) ∉ S := h
      have h' : ¬ (1 ≤ u + x) := fun h1 => h (by linarith)
      simp [Set.indicator_of_notMem hm, h']
  rw [hL, hR]
  exact integral_integral_swap hK

end OMA.Proof_mo_415689

theorem OMA.solution : type_of% @OMA.S_mo_415689.main := by
  refine ⟨OMA.Proof_mo_415689.exists_volterra, fun V hV => ?_⟩
  refine ⟨OMA.Proof_mo_415689.reflOp, OMA.Proof_mo_415689.reflOp_ne_zero, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  simp only [ContinuousLinearMap.comp_apply]
  rw [OMA.Proof_mo_415689.inner_volterra_refl_symm hV f g]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [OMA.Proof_mo_415689.inner_reflOp_left]
