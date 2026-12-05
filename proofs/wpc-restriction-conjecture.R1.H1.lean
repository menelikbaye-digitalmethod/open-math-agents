import OMAReductions.R_wpc_restriction_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter Real Metric

/-!
# Proof of `wpc-restriction-conjecture.R1.H1` (Planar Fourier Restriction, Fefferman-Zygmund)

For `p > 4`, we prove the `L^∞(S^1) → L^p(ℝ^2)` restriction estimate by the squaring argument:
1. Identify `EuclideanSpace ℝ (Fin 2)` with `ℂ` via a linear isometry equivalence `e2ToC`,
   and identify `volume.toSphere.map Subtype.val` on `ℂ` with the pushforward of Lebesgue measure
   on `(-π, π)` under `θ ↦ cos θ + sin θ * I`.
2. Square `(E f)(x)` and use `2π`-periodicity plus the 1D substitution `δ = 2 * arccos(r / 2)`
   and polar coordinates to write `(E f)(x)^2 = 𝓕 H (-(2 * π)⁻¹ • x)`,
   where `H` is supported on `ball 0 2` and `‖H ξ‖ ≤ 4 / (‖ξ‖ * √(4 - ‖ξ‖^2))`.
3. Bound `‖H‖_{L^q} < ∞` for `q = p / (p - 2) ∈ (1, 2)`.
4. Prove Hausdorff-Young `L^q → L^{q'}` (`q' = p / 2 > 2`) for compactly supported functions
   elementarily via Plancherel (Schwartz density + bump cutoff + Fatou) and layer-cake / Tonelli.
-/

namespace PlanarRestriction

open MeasureTheory Set Filter Real
open scoped ENNReal Real Topology FourierTransform SchwartzMap Pointwise Classical

lemma enorm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, norm_of_nonneg hr]

/-- Linear isometry equivalence from `EuclideanSpace ℝ (Fin 2)` to `ℂ`. -/
noncomputable def e2ToC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

lemma e2ToC_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (e2ToC x) (e2ToC y) = inner ℝ x y :=
  e2ToC.inner_map_map x y

/-- Unit circle parametrization `θ ↦ cos θ + sin θ * I`. -/
noncomputable def uCirc (θ : ℝ) : ℂ :=
  Complex.polarCoord.symm (1, θ)

lemma uCirc_apply (θ : ℝ) : uCirc θ = Complex.ofReal (cos θ) + Complex.ofReal (sin θ) * Complex.I := by
  simp [uCirc, Complex.polarCoord_symm_apply]

lemma norm_uCirc (θ : ℝ) : ‖uCirc θ‖ = 1 := by
  simp [uCirc]

lemma uCirc_periodic : Function.Periodic uCirc (2 * π) := by
  intro θ
  simp [uCirc_apply, cos_add_two_pi, sin_add_two_pi]

lemma measurable_uCirc : Measurable uCirc := by
  unfold uCirc
  exact (Complex.measurableEquivRealProd.symm.measurable.comp continuous_polarCoord_symm.measurable).comp
    (measurable_const.prodMk measurable_id)

/-- On `ℂ`, the pushforward of `volume.toSphere` equals the pushforward of `volume` on `(-π, π)`
under `uCirc`. -/
lemma toSphere_map_C_eq :
    (volume : Measure ℂ).toSphere.map Subtype.val =
      (volume.restrict (Ioo (-π) π)).map uCirc := by
  ext A hA
  have hsub_meas : MeasurableSet (Subtype.val ⁻¹' A : Set (Metric.sphere (0 : ℂ) 1)) :=
    measurable_subtype_coe hA
  rw [Measure.map_apply measurable_subtype_coe hA, Measure.map_apply measurable_uCirc hA]
  rw [Measure.toSphere_apply' volume hsub_meas]
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hdim]
  -- Compute volume (Ioo 0 1 • (Subtype.val '' (Subtype.val ⁻¹' A))) via Complex.lintegral_comp_polarCoord_symm
  let S : Set ℂ := Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) '' ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ⁻¹' A))
  have hS_eq : S = (Ioo (0 : ℝ) 1) • (A ∩ Metric.sphere (0 : ℂ) 1) := by
    simp [S, Set.image_preimage_eq_inter_range, Metric.sphere]
  have hvolS : (volume : Measure ℂ) S = ∫⁻ z : ℂ, S.indicator 1 z := by
    rw [lintegral_indicator_one]
    -- Show S is measurable via polar coordinates
    have hS_meas : MeasurableSet S := by
      have h1 : S = (fun z : ℂ => ‖z‖) ⁻¹' Ioo 0 1 ∩ (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) ⁻¹' A := by
        ext z
        rw [hS_eq]
        simp only [Set.mem_smul, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨r, hr, w, ⟨hwA, hws⟩, rfl⟩
          have hwn : ‖w‖ = 1 := by simpa using hws
          have hnorm : ‖r • w‖ = r := by rw [norm_smul, norm_of_nonneg hr.1.le, hwn, mul_one]
          refine ⟨by rw [hnorm]; exact hr, ?_⟩
          rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
          exact hwA
        · rintro ⟨hr, hzA⟩
          have hrpos : 0 < ‖z‖ := hr.1
          refine ⟨‖z‖, hr, (‖z‖⁻¹ : ℝ) • z, ⟨hzA, ?_⟩, ?_⟩
          · simp [inv_mul_cancel₀ hrpos.ne']
          · rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      rw [h1]
      exact (measurable_norm measurableSet_Ioo).inter
        ((measurable_norm.inv.smul measurable_id) hA)
    exact hS_meas
  rw [hvolS, ← Complex.lintegral_comp_polarCoord_symm]
  have hpoint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) =
      ((Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) p.1) *
        ((uCirc ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞) p.2) := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
    simp only [smul_eq_mul]
    have hmem : Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Ioo (0 : ℝ) 1 ∧ uCirc θ ∈ A := by
      rw [hS_eq]
      have hsymm : Complex.polarCoord.symm (r, θ) = r • uCirc θ := by
        simp [uCirc, Complex.polarCoord_symm_apply, Complex.real_smul, mul_add]
      rw [hsymm, Set.mem_smul]
      constructor
      · rintro ⟨t, ht, w, ⟨hwA, hws⟩, heq⟩
        have hwn : ‖w‖ = 1 := by simpa using hws
        have hteq : t = r := by
          have := congrArg norm heq
          rw [norm_smul, norm_smul, norm_of_nonneg ht.1.le, norm_of_nonneg hr0.le,
            hwn, norm_uCirc, mul_one, mul_one] at this
          exact this
        subst hteq
        have hweq : w = uCirc θ := smul_right_injective ℂ ht.1.ne' heq
        exact ⟨ht, hweq ▸ hwA⟩
      · rintro ⟨hr, huA⟩
        exact ⟨r, hr, uCirc θ, ⟨huA, by simp [norm_uCirc]⟩, rfl⟩
    by_cases h1 : r ∈ Ioo (0 : ℝ) 1
    · by_cases h2 : uCirc θ ∈ A
      · have hm : Complex.polarCoord.symm (r, θ) ∈ S := hmem.mpr ⟨h1, h2⟩
        rw [indicator_of_mem hm, indicator_of_mem h1, indicator_of_mem (show θ ∈ uCirc ⁻¹' A from h2)]
        simp
      · have hm : Complex.polarCoord.symm (r, θ) ∉ S := fun h => h2 (hmem.mp h).2
        rw [indicator_of_notMem hm, indicator_of_notMem (show θ ∉ uCirc ⁻¹' A from h2), mul_zero, mul_zero]
    · have hm : Complex.polarCoord.symm (r, θ) ∉ S := fun h => h1 (hmem.mp h).1
      rw [indicator_of_notMem hm, indicator_of_notMem h1, mul_zero, zero_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r))
      (g := (uCirc ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞))
      (ENNReal.measurable_ofReal.indicator measurableSet_Ioo).aemeasurable
      (measurable_const.indicator (measurable_uCirc hA)).aemeasurable]
  have hint_r : ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal (1 / 2) := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun r : ℝ => r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun r : ℝ => r) (continuousOn_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hnn]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp [integral_id]
  rw [hint_r, ← mul_assoc]
  have h2half : ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [Nat.cast_ofNat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2half, one_mul, lintegral_indicator_one (measurable_uCirc hA)]

/-- `e2ToC` transports the sphere measure on `EuclideanSpace ℝ (Fin 2)` to that on `ℂ`. -/
lemma toSphere_E2_map_e2ToC :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val).map e2ToC =
      (volume : Measure ℂ).toSphere.map Subtype.val := by
  have hmp : MeasurePreserving e2ToC volume volume := e2ToC.measurePreserving
  ext A hA
  rw [Measure.map_apply e2ToC.continuous.measurable hA,
      Measure.map_apply measurable_subtype_coe (e2ToC.continuous.measurable hA),
      Measure.map_apply measurable_subtype_coe hA]
  rw [Measure.toSphere_apply' volume (measurable_subtype_coe (e2ToC.continuous.measurable hA)),
      Measure.toSphere_apply' volume (measurable_subtype_coe hA)]
  have hdim1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hdim2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hdim1, hdim2]
  congr 1
  have hpre : e2ToC ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) '' ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ⁻¹' A))) =
      Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) '' ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ⁻¹' (e2ToC ⁻¹' A))) := by
    ext x
    simp only [mem_preimage, Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.mem_smul]
    constructor
    · rintro ⟨r, hr, w, ⟨hwA, hws⟩, hrew⟩
      refine ⟨r, hr, e2ToC.symm w, ⟨?_, ?_⟩, ?_⟩
      · simpa using hwA
      · simp only [Metric.mem_sphere, dist_zero_right] at hws ⊢
        simpa [e2ToC.symm.norm_map] using hws
      · apply e2ToC.injective
        simpa [map_smul] using hrew
    · rintro ⟨r, hr, y, ⟨hyA, hys⟩, rfl⟩
      refine ⟨r, hr, e2ToC y, ⟨hyA, ?_⟩, by simp [map_smul]⟩
      simp only [Metric.mem_sphere, dist_zero_right] at hys ⊢
      simpa [e2ToC.norm_map] using hys
  rw [← hpre, hmp.measure_preimage]
  have hS_meas : MeasurableSet (Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) '' ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ⁻¹' A))) := by
    have h1 : Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) '' ((Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) ⁻¹' A)) =
        (fun z : ℂ => ‖z‖) ⁻¹' Ioo 0 1 ∩ (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) ⁻¹' A := by
      ext z
      simp only [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.mem_smul, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, w, ⟨hwA, hws⟩, rfl⟩
        have hwn : ‖w‖ = 1 := by simpa using hws
        have hnorm : ‖r • w‖ = r := by rw [norm_smul, norm_of_nonneg hr.1.le, hwn, mul_one]
        refine ⟨by rw [hnorm]; exact hr, ?_⟩
        rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
        exact hwA
      · rintro ⟨hr, hzA⟩
        have hrpos : 0 < ‖z‖ := hr.1
        refine ⟨‖z‖, hr, (‖z‖⁻¹ : ℝ) • z, ⟨hzA, ?_⟩, ?_⟩
        · simp [inv_mul_cancel₀ hrpos.ne']
        · rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
    rw [h1]
    exact (measurable_norm measurableSet_Ioo).inter ((measurable_norm.inv.smul measurable_id) hA)
  exact hS_meas.nullMeasurableSet

/-- Periodic translation invariance on `Ioo (-π) π`. -/
lemma integral_Ioo_periodic_shift {g : ℝ → ℂ} (hg : Function.Periodic g (2 * π)) (a : ℝ) :
    ∫ θ in Ioo (-π) π, g (θ + a) = ∫ θ in Ioo (-π) π, g θ := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  rw [intervalIntegral.integral_comp_add_right]
  have h1 := hg.intervalIntegral_add_eq (-π + a) (-π)
  have heq1 : -π + a + 2 * π = π + a := by ring
  have heq2 : -π + 2 * π = π := by ring
  rw [heq1, heq2] at h1
  exact h1

/-- Trigonometric sum-to-product on `uCirc`. -/
lemma uCirc_add_uCirc (φ α : ℝ) :
    uCirc (φ - α) + uCirc (φ + α) = Complex.polarCoord.symm (2 * cos α, φ) := by
  apply Complex.ext
  · simp only [uCirc_apply, Complex.polarCoord_symm_apply, ← Complex.ofReal_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [cos_sub, cos_add]
    ring
  · simp only [uCirc_apply, Complex.polarCoord_symm_apply, ← Complex.ofReal_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [sin_sub, sin_add]
    ring

/-- The explicit Fourier preimage kernel `H` for `(E f)^2`. -/
noncomputable def sqKernel (f : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  if ξ ∈ Complex.polarCoord.source ∧ ‖ξ‖ < 2 then
    let r := ‖ξ‖
    let φ := Complex.arg ξ
    let α := arccos (r / 2)
    ((4 / (r * sqrt (4 - r ^ 2)) : ℝ) : ℂ) *
      (f (uCirc (φ - α)) * f (uCirc (φ + α)))
  else 0

lemma measurable_sqKernel {f : ℂ → ℂ} (hf : Measurable f) : Measurable (sqKernel f) := by
  unfold sqKernel
  have hset : MeasurableSet {ξ : ℂ | ξ ∈ Complex.polarCoord.source ∧ ‖ξ‖ < 2} :=
    Complex.polarCoord.open_source.measurableSet.inter (measurableSet_lt measurable_norm measurable_const)
  refine Measurable.ite hset ?_ measurable_const
  have h1 : Measurable (fun ξ : ℂ => ((4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) : ℝ) : ℂ)) := by
    refine Complex.measurable_ofReal.comp ?_
    exact measurable_const.div (measurable_norm.mul
      (continuous_sqrt.measurable.comp (measurable_const.sub (measurable_norm.pow_const 2))))
  have hα : Measurable (fun ξ : ℂ => arccos (‖ξ‖ / 2)) :=
    continuous_arccos.measurable.comp (measurable_norm.div_const 2)
  have hφ : Measurable (fun ξ : ℂ => Complex.arg ξ) := Complex.measurable_arg
  have hf1 : Measurable (fun ξ : ℂ => f (uCirc (Complex.arg ξ - arccos (‖ξ‖ / 2)))) :=
    hf.comp (measurable_uCirc.comp (hφ.sub hα))
  have hf2 : Measurable (fun ξ : ℂ => f (uCirc (Complex.arg ξ + arccos (‖ξ‖ / 2)))) :=
    hf.comp (measurable_uCirc.comp (hφ.add hα))
  exact h1.mul (hf1.mul hf2)

lemma sqKernel_eq_zero_of_ge {f : ℂ → ℂ} {ξ : ℂ} (hξ : 2 ≤ ‖ξ‖) : sqKernel f ξ = 0 := by
  unfold sqKernel
  rw [if_neg]
  intro h
  linarith [h.2]

lemma norm_sqKernel_le {f : ℂ → ℂ} (hfb : ∀ w, ‖f w‖ ≤ 1) (ξ : ℂ) :
    ‖sqKernel f ξ‖ ≤ if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0 := by
  unfold sqKernel
  split_ifs with h1 h2 h2
  · rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity), norm_mul]
    have hmul : ‖f (uCirc (Complex.arg ξ - arccos (‖ξ‖ / 2)))‖ *
        ‖f (uCirc (Complex.arg ξ + arccos (‖ξ‖ / 2)))‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) := mul_one _
  · exfalso
    apply h2
    refine ⟨?_, h1.2⟩
    have hne : ξ ≠ 0 := by
      intro h0
      subst h0
      have := h1.1
      simp [Complex.polarCoord_source, Complex.mem_slitPlane_iff] at this
    exact norm_pos_iff.mpr hne
  · simp only [norm_zero]
    positivity
  · simp

/-- `L^q` integrability of the radial kernel `4 / (r √(4 - r^2))` on `ball 0 2` for `1 < q < 2`. -/
lemma kernel_Lq_lt_top {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    (∫⁻ ξ : ℂ, ENNReal.ofReal ((if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0) ^ q)) < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hpoint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal
        ((if 0 < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < 2
          then 4 / (‖Complex.polarCoord.symm p‖ * sqrt (4 - ‖Complex.polarCoord.symm p‖ ^ 2))
          else 0) ^ q) =
      (Ioo (0 : ℝ) 2).indicator (fun r => ENNReal.ofReal (r * (4 / (r * sqrt (4 - r ^ 2))) ^ q)) p.1 * 1 := by
    rintro ⟨r, θ⟩ ⟨hr0, _⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    simp only [smul_eq_mul, mul_one, hnorm]
    by_cases hr2 : r < 2
    · have hmem : r ∈ Ioo (0 : ℝ) 2 := ⟨hr0, hr2⟩
      rw [if_pos ⟨hr0, hr2⟩, indicator_of_mem hmem, ← ENNReal.ofReal_mul hr0.le]
    · have hmem : r ∉ Ioo (0 : ℝ) 2 := fun h => hr2 h.2
      rw [if_neg (fun h => hr2 h.2), indicator_of_notMem hmem, zero_rpow (by linarith),
          ENNReal.ofReal_zero, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_r : Measurable (Ioo (0 : ℝ) 2 |>.indicator
      fun r : ℝ => ENNReal.ofReal (r * (4 / (r * sqrt (4 - r ^ 2))) ^ q)) := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    refine ENNReal.measurable_ofReal.comp (measurable_id.mul ?_)
    exact (measurable_const.div (measurable_id.mul
      (continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))).pow_const q
  rw [lintegral_prod_mul hmeas_r.aemeasurable measurable_const.aemeasurable]
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ, volume_Ioo]
  refine ENNReal.mul_lt_top ?_ (by simp)
  have hsub : Ioo (0 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
  rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]
  -- Split Ioo 0 2 into Ioo 0 1 and Ico 1 2
  have hsplit : Ioo (0 : ℝ) 2 = Ioo 0 1 ∪ Ico 1 2 := by
    ext r; simp only [mem_Ioo, mem_union, mem_Ico]; constructor <;> intro h
    · by_cases hr : r < 1
      · left; exact ⟨h.1, hr⟩
      · right; exact ⟨not_lt.mp hr, h.2⟩
    · rcases h with h | h <;> constructor <;> linarith
  rw [hsplit]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · -- On Ioo 0 1: 4 - r^2 ≥ 3, so integrand ≤ 4^q * r^(1 - q)
    have hle : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r * (4 / (r * sqrt (4 - r ^ 2))) ^ q) ≤
          ENNReal.ofReal ((4 : ℝ) ^ q * r ^ (1 - q)) := by
      intro r ⟨hr0, hr1⟩
      apply ENNReal.ofReal_le_ofReal
      have hsq : 1 ≤ sqrt (4 - r ^ 2) := by
        rw [← sqrt_one]
        apply sqrt_le_sqrt
        nlinarith
      have hdiv : 4 / (r * sqrt (4 - r ^ 2)) ≤ 4 / r := by
        gcongr
        nlinarith
      have hpow : (4 / (r * sqrt (4 - r ^ 2))) ^ q ≤ (4 / r) ^ q :=
        rpow_le_rpow (by positivity) hdiv (by linarith)
      calc r * (4 / (r * sqrt (4 - r ^ 2))) ^ q
          ≤ r * (4 / r) ^ q := mul_le_mul_of_nonneg_left hpow hr0.le
        _ = r * ((4 : ℝ) ^ q / r ^ q) := by rw [div_rpow (by norm_num) hr0.le]
        _ = (4 : ℝ) ^ q * (r ^ (1 : ℝ) * r ^ (-q)) := by
            rw [rpow_one, rpow_neg hr0.le]; ring
        _ = (4 : ℝ) ^ q * r ^ (1 - q) := by rw [← rpow_add hr0, sub_eq_add_neg]
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo
      (Filter.Eventually.of_forall hle)) ?_
    have hint : IntegrableOn (fun r : ℝ => (4 : ℝ) ^ q * r ^ (1 - q)) (Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)).const_mul _
    exact (hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (by positivity) (rpow_nonneg hr.1.le _))).mp hint.hasFiniteIntegral
  · -- On Ico 1 2: r ≥ 1 and 4 - r^2 = (2 - r)(2 + r) ≥ 2 - r, so integrand ≤ 2 * 4^q * (2 - r)^(-q/2)
    have hle : ∀ r ∈ Ico (1 : ℝ) 2,
        ENNReal.ofReal (r * (4 / (r * sqrt (4 - r ^ 2))) ^ q) ≤
          ENNReal.ofReal ((2 * (4 : ℝ) ^ q) * (2 - r) ^ (-q / 2)) := by
      intro r ⟨hr1, hr2⟩
      apply ENNReal.ofReal_le_ofReal
      have hr0 : 0 < r := by linarith
      have h2r : 0 < 2 - r := by linarith
      have hsq : sqrt (2 - r) ≤ sqrt (4 - r ^ 2) := by
        apply sqrt_le_sqrt
        nlinarith
      have hden : sqrt (2 - r) ≤ r * sqrt (4 - r ^ 2) := by
        calc sqrt (2 - r) = 1 * sqrt (2 - r) := (one_mul _).symm
          _ ≤ r * sqrt (4 - r ^ 2) := mul_le_mul hr1 hsq (sqrt_nonneg _) hr0.le
      have hdiv : 4 / (r * sqrt (4 - r ^ 2)) ≤ 4 / sqrt (2 - r) :=
        div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr h2r) hden
      have hpow : (4 / (r * sqrt (4 - r ^ 2))) ^ q ≤ (4 / sqrt (2 - r)) ^ q :=
        rpow_le_rpow (by positivity) hdiv (by linarith)
      have hsqrt_pow : (sqrt (2 - r)) ^ q = (2 - r) ^ (q / 2) := by
        rw [sqrt_eq_rpow, ← rpow_mul h2r.le]
        ring_nf
      calc r * (4 / (r * sqrt (4 - r ^ 2))) ^ q
          ≤ 2 * (4 / sqrt (2 - r)) ^ q := mul_le_mul hr2.le hpow (by positivity) (by norm_num)
        _ = 2 * ((4 : ℝ) ^ q / (2 - r) ^ (q / 2)) := by
            rw [div_rpow (by norm_num) (sqrt_nonneg _), hsqrt_pow]
        _ = (2 * (4 : ℝ) ^ q) * (2 - r) ^ (-q / 2) := by
            rw [neg_div, rpow_neg h2r.le]; ring
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ico
      (Filter.Eventually.of_forall hle)) ?_
    have hint0 : IntegrableOn (fun s : ℝ => (2 * (4 : ℝ) ^ q) * s ^ (-q / 2)) (Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)).const_mul _
    have hint1 : IntegrableOn (fun r : ℝ => (2 * (4 : ℝ) ^ q) * (2 - r) ^ (-q / 2)) (Ioo 1 2) volume := by
      have h0 : Integrable ((Ioo (0 : ℝ) 1).indicator (fun s : ℝ => (2 * (4 : ℝ) ^ q) * s ^ (-q / 2))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr hint0
      have h1 := h0.comp_sub_left (2 : ℝ)
      have heq : (fun r : ℝ => (Ioo (0 : ℝ) 1).indicator (fun s : ℝ => (2 * (4 : ℝ) ^ q) * s ^ (-q / 2)) (2 - r)) =
          (Ioo (1 : ℝ) 2).indicator (fun r : ℝ => (2 * (4 : ℝ) ^ q) * (2 - r) ^ (-q / 2)) := by
        ext r
        by_cases hr : r ∈ Ioo (1 : ℝ) 2
        · have h2r : 2 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
          rw [indicator_of_mem h2r, indicator_of_mem hr]
        · have h2r : 2 - r ∉ Ioo (0 : ℝ) 1 := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem h2r, indicator_of_notMem hr]
      rw [heq] at h1
      exact (integrable_indicator_iff measurableSet_Ioo).mp h1
    have hint2 : IntegrableOn (fun r : ℝ => (2 * (4 : ℝ) ^ q) * (2 - r) ^ (-q / 2)) (Ico 1 2) volume :=
      hint1.congr_set_ae Ioo_ae_eq_Ico.symm
    exact (hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      exact mul_nonneg (by positivity) (rpow_nonneg (by linarith [hr.2]) _))).mp hint2.hasFiniteIntegral

/-- `sqKernel f` is integrable whenever `‖f‖ ≤ 1`. -/
lemma integrable_sqKernel {f : ℂ → ℂ} (hf : Measurable f) (hfb : ∀ w, ‖f w‖ ≤ 1) :
    Integrable (sqKernel f) volume := by
  have hlt := kernel_Lq_lt_top (q := 3 / 2) (by norm_num) (by norm_num)
  -- Actually bound ‖sqKernel f‖ ≤ 1 + ‖sqKernel f‖^(3/2) on ball 0 2
  refine ⟨(measurable_sqKernel hf).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∀ ξ : ℂ, ‖sqKernel f ξ‖ₑ ≤
      (Metric.ball (0 : ℂ) 2).indicator (fun _ => (1 : ℝ≥0∞)) ξ +
      ENNReal.ofReal ((if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0) ^ (3 / 2 : ℝ)) := by
    intro ξ
    by_cases h2 : ‖ξ‖ < 2
    · by_cases h0 : 0 < ‖ξ‖
      · have hnorm := norm_sqKernel_le hfb ξ
        rw [if_pos ⟨h0, h2⟩] at hnorm
        set A := 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2))
        have hA : 0 ≤ A := by positivity
        have h1 : ‖sqKernel f ξ‖ ≤ 1 + A ^ (3 / 2 : ℝ) := by
          by_cases hA1 : A ≤ 1
          · linarith [rpow_nonneg hA (3 / 2 : ℝ)]
          · have hA_ge1 : 1 ≤ A := le_of_not_ge hA1
            have hAp : A ≤ A ^ (3 / 2 : ℝ) := by
              calc A = A ^ (1 : ℝ) := (rpow_one A).symm
                _ ≤ A ^ (3 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hA_ge1 (by norm_num)
            linarith
        have hmem : ξ ∈ Metric.ball (0 : ℂ) 2 := by simpa using h2
        rw [indicator_of_mem hmem, if_pos ⟨h0, h2⟩, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (rpow_nonneg hA _)]
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h1
      · have hξ0 : ξ = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
        subst hξ0
        have : sqKernel f 0 = 0 := by
          unfold sqKernel
          rw [if_neg]
          intro h
          have := h.1
          simp [Complex.polarCoord_source, Complex.mem_slitPlane_iff] at this
        simp [this]
    · rw [sqKernel_eq_zero_of_ge (not_lt.mp h2)]
      simp
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left (measurable_const.indicator Metric.isOpen_ball.measurableSet)]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hlt⟩

/-- Squaring identity: `(E f)(x)^2 = 𝓕 (sqKernel f) (-(2 * π)⁻¹ • x)`. -/
lemma sq_extension_eq_fourierIntegral {f : ℂ → ℂ} (hf : Measurable f) (hfb : ∀ w, ‖f w‖ ≤ 1) (x : ℂ) :
    (∫ θ in Ioo (-π) π,
        Complex.exp (Complex.I * ((inner ℝ x (uCirc θ) : ℝ) : ℂ)) * f (uCirc θ)) ^ 2 =
      𝓕 (sqKernel f) (-(2 * π)⁻¹ • x) := by
  let eker (w : ℂ) : ℂ := Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ))
  have heker_norm : ∀ w, ‖eker w‖ = 1 := by
    intro w
    dsimp [eker]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have heker_add : ∀ w₁ w₂, eker (w₁ + w₂) = eker w₁ * eker w₂ := by
    intro w₁ w₂
    dsimp only [eker]
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hint1 : IntegrableOn (fun θ => eker (uCirc θ) * f (uCirc θ)) (Ioo (-π) π) volume := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp)) ?_ ?_
    · exact (((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp ((innerSL ℝ x).continuous.measurable.comp measurable_uCirc)))).mul
        (hf.comp measurable_uCirc)).aestronglyMeasurable)
    · filter_upwards with θ
      rw [norm_mul, heker_norm, one_mul]
      exact hfb _
  -- Step 1: square as iterated integral
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => eker (uCirc θ₁ + uCirc θ₂) * (f (uCirc θ₁) * f (uCirc θ₂))
  have hG_eq : ∀ θ₁ θ₂, G θ₁ θ₂ = (eker (uCirc θ₁) * f (uCirc θ₁)) * (eker (uCirc θ₂) * f (uCirc θ₂)) := by
    intro θ₁ θ₂; dsimp [G]; rw [heker_add]; ring
  have hstep1 : (∫ θ in Ioo (-π) π, eker (uCirc θ) * f (uCirc θ)) ^ 2 =
      ∫ θ₁ in Ioo (-π) π, ∫ θ₂ in Ioo (-π) π, G θ₁ θ₂ := by
    rw [sq, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ₁ _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ₂ _ => ?_
    rw [hG_eq]
  -- Step 2: shift θ₂ ↦ θ₁ + δ using 2π-periodicity
  have hstep2 : (∫ θ₁ in Ioo (-π) π, ∫ θ₂ in Ioo (-π) π, G θ₁ θ₂) =
      ∫ θ₁ in Ioo (-π) π, ∫ δ in Ioo (-π) π, G θ₁ (θ₁ + δ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ₁ _ => ?_
    have hper : Function.Periodic (fun θ₂ => G θ₁ θ₂) (2 * π) := by
      intro θ₂; dsimp [G]; rw [uCirc_periodic]
    simpa [add_comm] using (integral_Ioo_periodic_shift hper θ₁).symm
  -- Step 3: Fubini swap (θ₁, δ) ↦ (δ, θ₁)
  have hG_int_prod : Integrable (fun p : ℝ × ℝ => G p.1 (p.1 + p.2))
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π))) := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ))
      (integrable_const (1 : ℝ)) ?_ ?_
    · have hm : Measurable (fun p : ℝ × ℝ => G p.1 (p.1 + p.2)) := by
        have hm1 : Measurable (fun p : ℝ × ℝ => uCirc p.1) := measurable_uCirc.comp measurable_fst
        have hm2 : Measurable (fun p : ℝ × ℝ => uCirc (p.1 + p.2)) :=
          measurable_uCirc.comp (measurable_fst.add measurable_snd)
        exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp ((innerSL ℝ x).continuous.measurable.comp (hm1.add hm2))))).mul
          ((hf.comp hm1).mul (hf.comp hm2))
      exact hm.aestronglyMeasurable
    · filter_upwards with p
      dsimp [G]
      rw [norm_mul, heker_norm, one_mul, norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hstep3 : (∫ θ₁ in Ioo (-π) π, ∫ δ in Ioo (-π) π, G θ₁ (θ₁ + δ)) =
      ∫ δ in Ioo (-π) π, ∫ θ₁ in Ioo (-π) π, G θ₁ (θ₁ + δ) :=
    integral_integral_swap hG_int_prod
  -- Step 4: shift θ₁ ↦ φ - δ / 2 using 2π-periodicity
  have hstep4 : (∫ δ in Ioo (-π) π, ∫ θ₁ in Ioo (-π) π, G θ₁ (θ₁ + δ)) =
      ∫ δ in Ioo (-π) π, ∫ φ in Ioo (-π) π, G (φ - δ / 2) (φ + δ / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun δ _ => ?_
    have hper : Function.Periodic (fun θ₁ => G θ₁ (θ₁ + δ)) (2 * π) := by
      intro θ₁
      dsimp [G]
      have h1 : θ₁ + 2 * π + δ = (θ₁ + δ) + 2 * π := by ring
      rw [uCirc_periodic, h1, uCirc_periodic]
    have hsh := integral_Ioo_periodic_shift hper (-δ / 2)
    rw [← hsh]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have ha : φ + -δ / 2 = φ - δ / 2 := by ring
    have hb : φ - δ / 2 + δ = φ + δ / 2 := by ring
    rw [ha, hb]
  -- Step 5: symmetry δ ↔ -δ gives 2 * ∫ δ in Ioo 0 π
  let K : ℝ → ℂ := fun δ => ∫ φ in Ioo (-π) π, G (φ - δ / 2) (φ + δ / 2)
  have hK_even : ∀ δ, K (-δ) = K δ := by
    intro δ
    dsimp [K, G]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have ha : φ - -δ / 2 = φ + δ / 2 := by ring
    have hb : φ + -δ / 2 = φ - δ / 2 := by ring
    rw [ha, hb, add_comm (uCirc (φ + δ / 2)), mul_comm (f (uCirc (φ + δ / 2)))]
  have hK_int : IntegrableOn K (Ioo (-π) π) volume := by
    have hswap := hG_int_prod.swap
    -- Direct norm bound ‖K δ‖ ≤ 2π
    refine Integrable.mono' (g := fun _ => (2 * π : ℝ)) (integrableOn_const (by simp)) ?_ ?_
    · have hm : Measurable (fun p : ℝ × ℝ => G (p.2 - p.1 / 2) (p.2 + p.1 / 2)) := by
        have hm1 : Measurable (fun p : ℝ × ℝ => uCirc (p.2 - p.1 / 2)) :=
          measurable_uCirc.comp (measurable_snd.sub (measurable_fst.div_const 2))
        have hm2 : Measurable (fun p : ℝ × ℝ => uCirc (p.2 + p.1 / 2)) :=
          measurable_uCirc.comp (measurable_snd.add (measurable_fst.div_const 2))
        exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp ((innerSL ℝ x).continuous.measurable.comp (hm1.add hm2))))).mul
          ((hf.comp hm1).mul (hf.comp hm2))
      exact (hm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    · filter_upwards with δ
      calc ‖K δ‖ ≤ ∫ φ in Ioo (-π) π, ‖G (φ - δ / 2) (φ + δ / 2)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo (-π) π, (1 : ℝ) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo fun φ _ => ?_
            · have hm : Measurable (fun φ : ℝ => G (φ - δ / 2) (φ + δ / 2)) := by
                have hm1 : Measurable (fun φ : ℝ => uCirc (φ - δ / 2)) := measurable_uCirc.comp (measurable_id.sub measurable_const)
                have hm2 : Measurable (fun φ : ℝ => uCirc (φ + δ / 2)) := measurable_uCirc.comp (measurable_id.add measurable_const)
                exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
                  (Complex.measurable_ofReal.comp ((innerSL ℝ x).continuous.measurable.comp (hm1.add hm2))))).mul
                  ((hf.comp hm1).mul (hf.comp hm2))
              exact (Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
                hm.aestronglyMeasurable (Filter.Eventually.of_forall fun φ => by
                  dsimp [G]; rw [norm_mul, heker_norm, one_mul, norm_mul]
                  calc _ ≤ 1 * 1 := mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one
                    _ = 1 := one_mul 1)).norm
            · dsimp [G]; rw [norm_mul, heker_norm, one_mul, norm_mul]
              calc _ ≤ 1 * 1 := mul_le_mul (hfb _) (hfb _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
        _ = 2 * π := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_Ioo,
                ENNReal.toReal_ofReal (by linarith [pi_pos])]
            ring
  have hstep5 : (∫ δ in Ioo (-π) π, K δ) = (2 : ℂ) * ∫ δ in Ioo 0 π, K δ := by
    have hunion : Ioo (-π) π =ᵐ[volume] (Ioo (-π) 0 ∪ Ioo 0 π : Set ℝ) := by
      have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun t ⟨ht1, ht2⟩ => ?_) h0
        simp only [mem_Ioo, mem_union, not_or, not_and_or, not_lt] at ht1 ht2
        have : t = 0 := by rcases ht2 with ⟨h1 | h1, h2 | h2⟩ <;> linarith [ht1.1, ht1.2]
        exact this
      · refine measure_mono_null (fun t ⟨ht1, ht2⟩ => ?_) (by simp : volume (∅ : Set ℝ) = 0)
        simp only [mem_Ioo, mem_union] at ht1 ht2
        rcases ht1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd ⟨h1, by linarith [pi_pos]⟩ ht2
        · exact absurd ⟨by linarith [pi_pos], h2⟩ ht2
    rw [setIntegral_congr_set hunion]
    have hdisj : Disjoint (Ioo (-π) 0) (Ioo 0 π) :=
      Set.disjoint_left.mpr fun t h1 h2 => lt_asymm h1.2 h2.1
    rw [setIntegral_union hdisj measurableSet_Ioo
        (hK_int.mono_set (Ioo_subset_Ioo le_rfl pi_pos.le))
        (hK_int.mono_set (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl))]
    have hneg : ∫ δ in Ioo (-π) 0, K δ = ∫ δ in Ioo 0 π, K δ := by
      have himg : Neg.neg '' Ioo (0 : ℝ) π = Ioo (-π) 0 := by
        ext t; simp only [mem_image, mem_Ioo]
        constructor
        · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun δ _ => ?_
      simp [hK_even]
    rw [hneg, two_mul]
  -- Step 6: 1D substitution δ = 2 * arccos(r / 2) on Ioo 0 2
  let ψ : ℝ → ℝ := fun r => 2 * arccos (r / 2)
  have hψ_img : ψ '' Ioo (0 : ℝ) 2 = Ioo 0 π := by
    ext δ
    simp only [mem_image, mem_Ioo, ψ]
    constructor
    · rintro ⟨r, ⟨hr0, hr2⟩, rfl⟩
      have hlt1 : r / 2 < 1 := by linarith
      have hgt0 : 0 < r / 2 := by linarith
      have ha1 : 0 < arccos (r / 2) := arccos_pos.mpr hlt1
      have ha2 : arccos (r / 2) < π / 2 := by
        rw [← arccos_zero]
        exact arccos_lt_arccos (by norm_num) hgt0 hlt1.le
      constructor <;> linarith
    · rintro ⟨h0, hpi⟩
      refine ⟨2 * cos (δ / 2), ⟨?_, ?_⟩, ?_⟩
      · have : 0 < cos (δ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
      · have : cos (δ / 2) < 1 := by
          have h1 := cos_le_one (δ / 2)
          have hne : cos (δ / 2) ≠ 1 := by
            intro h
            have hsin : sin (δ / 2) = 0 := by
              have := sin_sq_add_cos_sq (δ / 2); rw [h] at this; nlinarith
            have hpos := sin_pos_of_pos_of_lt_pi (by linarith : 0 < δ / 2) (by linarith : δ / 2 < π)
            linarith
          exact lt_of_le_of_ne h1 hne
        linarith
      · rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
            arccos_cos (by linarith) (by linarith)]
        ring
  have hψ_inj : Set.InjOn ψ (Ioo (0 : ℝ) 2) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp [ψ] at heq
    have h1 : arccos (r₁ / 2) = arccos (r₂ / 2) := by linarith
    have h2 : cos (arccos (r₁ / 2)) = cos (arccos (r₂ / 2)) := congrArg cos h1
    rw [cos_arccos (by linarith [hr₁.1]) (by linarith [hr₁.2]),
        cos_arccos (by linarith [hr₂.1]) (by linarith [hr₂.2])] at h2
    linarith
  have hψ_deriv : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivWithinAt ψ (-2 / sqrt (4 - r ^ 2)) (Ioo 0 2) r := by
    intro r ⟨hr0, hr2⟩
    have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := (hasDerivAt_id r).div_const 2
    have hd2 := hasDerivAt_arccos (by linarith : r / 2 ≠ -1) (by linarith : r / 2 ≠ 1)
    have hd3 := (hd2.comp r hd1).const_mul 2
    change HasDerivAt ψ (2 * (-(1 / sqrt (1 - (r / 2) ^ 2)) * (1 / 2))) r at hd3
    have heq : 2 * (-(1 / sqrt (1 - (r / 2) ^ 2)) * (1 / 2)) = -2 / sqrt (4 - r ^ 2) := by
      have hsq : sqrt (1 - (r / 2) ^ 2) = sqrt (4 - r ^ 2) / 2 := by
        rw [show 1 - (r / 2) ^ 2 = (4 - r ^ 2) / 4 by ring, sqrt_div (by nlinarith),
            show sqrt 4 = 2 by norm_num]
      rw [hsq]
      have hpos : sqrt (4 - r ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
      field_simp
    rw [heq] at hd3
    exact hd3.hasDerivWithinAt
  have hstep6 : (2 : ℂ) * ∫ δ in Ioo 0 π, K δ =
      ∫ r in Ioo (0 : ℝ) 2, ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) * K (2 * arccos (r / 2)) := by
    rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr2⟩ => ?_
    have habs : |-2 / sqrt (4 - r ^ 2)| = 2 / sqrt (4 - r ^ 2) := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (sqrt_pos.mpr (by nlinarith))]
    rw [habs, Complex.real_smul]
    push_cast
    ring
  -- Step 7: connect to 𝓕 (sqKernel f) via Complex.integral_comp_polarCoord_symm
  have hstep7 : 𝓕 (sqKernel f) (-(2 * π)⁻¹ • x) =
      ∫ r in Ioo (0 : ℝ) 2, ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) * K (2 * arccos (r / 2)) := by
    have hfi : 𝓕 (sqKernel f) (-(2 * π)⁻¹ • x) =
        ∫ ξ : ℂ, eker ξ * sqKernel f ξ := by
      rw [fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [eker, fourierChar_apply, Circle.smul_def, smul_eq_mul,
        inner_smul_right, real_inner_comm ξ x]
      congr 2
      have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
      push_cast
      have hpiC : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero hpi)
      field_simp [hpiC]
    rw [hfi, ← Complex.integral_comp_polarCoord_symm]
    have hpoint : ∀ p ∈ polarCoord.target,
        p.1 • (eker (Complex.polarCoord.symm p) * sqKernel f (Complex.polarCoord.symm p)) =
        (Ioo (0 : ℝ) 2).indicator (fun r => ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
          G (p.2 - arccos (r / 2)) (p.2 + arccos (r / 2))) p.1 := by
      rintro ⟨r, φ⟩ ⟨hr0, hφ⟩
      have hmem_src : Complex.polarCoord.symm (r, φ) ∈ Complex.polarCoord.source :=
        Complex.polarCoord.map_target ⟨hr0, hφ⟩
      have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
      have harg : Complex.arg (Complex.polarCoord.symm (r, φ)) = φ := by
        have hri := Complex.polarCoord.right_inv (show (r, φ) ∈ Complex.polarCoord.target from ⟨hr0, hφ⟩)
        rw [Complex.polarCoord_apply] at hri
        exact congrArg Prod.snd hri
      by_cases hr2 : r < 2
      · have hIoo : r ∈ Ioo (0 : ℝ) 2 := ⟨hr0, hr2⟩
        rw [indicator_of_mem hIoo]
        unfold sqKernel
        rw [if_pos ⟨hmem_src, hnorm.symm ▸ hr2⟩, hnorm, harg]
        dsimp only [G]
        have hr0' : 0 < r := hr0
        rw [uCirc_add_uCirc, cos_arccos (by linarith) (by linarith),
            mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [Complex.real_smul]
        have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        push_cast
        field_simp [hrne]
      · have hIoo : r ∉ Ioo (0 : ℝ) 2 := fun h => hr2 h.2
        rw [indicator_of_notMem hIoo]
        unfold sqKernel
        rw [if_neg (fun h => hr2 (hnorm ▸ h.2)), mul_zero, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    -- Integrability on polarCoord.target follows from integrability of sqKernel
    have hint_pol : Integrable (fun p : ℝ × ℝ =>
        (Ioo (0 : ℝ) 2).indicator (fun r => ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
          G (p.2 - arccos (r / 2)) (p.2 + arccos (r / 2))) p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
      have hint_ek : Integrable (fun ξ : ℂ => eker ξ * sqKernel f ξ) volume := by
        refine (integrable_sqKernel hf hfb).norm.mono' ?_ ?_
        · exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.measurable_ofReal.comp (innerSL ℝ x).continuous.measurable))).mul
            (measurable_sqKernel hf)).aestronglyMeasurable
        · filter_upwards with ξ
          rw [norm_mul, heker_norm, one_mul]
      -- Use lintegral bound via Complex.lintegral_comp_polarCoord_symm
      refine ⟨?_, ?_⟩
      · have hm : Measurable (fun p : ℝ × ℝ =>
            (Ioo (0 : ℝ) 2).indicator (fun r => ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
              G (p.2 - arccos (r / 2)) (p.2 + arccos (r / 2))) p.1) := by
          have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 2} :=
            measurable_fst measurableSet_Ioo
          have hfun : Measurable (fun p : ℝ × ℝ => ((4 / sqrt (4 - p.1 ^ 2) : ℝ) : ℂ) *
              G (p.2 - arccos (p.1 / 2)) (p.2 + arccos (p.1 / 2))) := by
            have hc : Measurable (fun p : ℝ × ℝ => ((4 / sqrt (4 - p.1 ^ 2) : ℝ) : ℂ)) :=
              Complex.measurable_ofReal.comp (measurable_const.div
                (continuous_sqrt.measurable.comp (measurable_const.sub (measurable_fst.pow_const 2))))
            have hα : Measurable (fun p : ℝ × ℝ => arccos (p.1 / 2)) :=
              continuous_arccos.measurable.comp (measurable_fst.div_const 2)
            have hu1 := measurable_uCirc.comp (measurable_snd.sub hα)
            have hu2 := measurable_uCirc.comp (measurable_snd.add hα)
            exact hc.mul ((Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.measurable_ofReal.comp ((innerSL ℝ x).continuous.measurable.comp (hu1.add hu2))))).mul
              ((hf.comp hu1).mul (hf.comp hu2)))
          have heq : (fun p : ℝ × ℝ =>
              (Ioo (0 : ℝ) 2).indicator (fun r => ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
                G (p.2 - arccos (r / 2)) (p.2 + arccos (r / 2))) p.1) =
              Set.indicator {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 2} (fun p : ℝ × ℝ =>
                ((4 / sqrt (4 - p.1 ^ 2) : ℝ) : ℂ) *
                G (p.2 - arccos (p.1 / 2)) (p.2 + arccos (p.1 / 2))) := by
            ext p
            by_cases h : p.1 ∈ Ioo (0 : ℝ) 2
            · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 2} from h)]
            · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 2} from h)]
          rw [heq]
          exact hfun.indicator hset
        exact hm.aestronglyMeasurable
      · rw [HasFiniteIntegral, Measure.prod_restrict, ← Measure.volume_eq_prod, ← polarCoord_target]
        have hcongr : ∀ p ∈ polarCoord.target,
            ‖(Ioo (0 : ℝ) 2).indicator (fun r => ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
              G (p.2 - arccos (r / 2)) (p.2 + arccos (r / 2))) p.1‖ₑ =
            ENNReal.ofReal p.1 • ‖eker (Complex.polarCoord.symm p) * sqKernel f (Complex.polarCoord.symm p)‖ₑ := by
          intro p hp
          rw [← hpoint p hp, enorm_smul, enorm_eq_ofReal hp.1.le, smul_eq_mul]
        rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
            Complex.lintegral_comp_polarCoord_symm (f := fun ξ => ‖eker ξ * sqKernel f ξ‖ₑ)]
        exact hint_ek.hasFiniteIntegral
    rw [integral_prod _ hint_pol]
    have hsplit_r : ∀ r ∈ Ioi (0 : ℝ),
        (∫ φ in Ioo (-π) π, (Ioo (0 : ℝ) 2).indicator (fun r =>
          ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) *
            G (φ - arccos (r / 2)) (φ + arccos (r / 2))) r) =
        (Ioo (0 : ℝ) 2).indicator (fun r =>
          ((4 / sqrt (4 - r ^ 2) : ℝ) : ℂ) * K (2 * arccos (r / 2))) r := by
      intro r _
      by_cases hr2 : r ∈ Ioo (0 : ℝ) 2
      · rw [indicator_of_mem hr2]
        simp_rw [indicator_of_mem hr2, integral_const_mul]
        congr 1
        dsimp only [K]
        refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
        ring_nf
      · rw [indicator_of_notMem hr2]
        simp [indicator_of_notMem hr2]
    have hsub02 : Ioo (0 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr => hr.1
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit_r,
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr hsub02]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7]

/-- Plancherel inequality for compactly supported `L^2` functions on `ℂ`, proved via Schwartz
density, a smooth bump cutoff, `SchwartzMap.integral_norm_sq_fourier`, and Fatou's lemma. -/
lemma plancherel_ball {h : ℂ → ℂ} (hm : Measurable h) (hsupp : ∀ w, 2 ≤ ‖w‖ → h w = 0)
    (h2 : MemLp h 2 volume) :
    ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ w : ℂ, ‖h w‖ₑ ^ (2 : ℝ) := by
  -- Smooth compactly supported bump χ with χ = 1 on closedBall 0 2 and support ⊆ ball 0 3
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ_one : ∀ w, ‖w‖ ≤ 2 → χ w = 1 := fun w hw => χ.one_of_mem_closedBall (by simpa using hw)
  have hχ_le : ∀ w, ‖χ w‖ ≤ 1 := fun w => by
    rw [norm_of_nonneg (χ.nonneg' w)]; exact χ.le_one
  have hχ_zero : ∀ w, 3 ≤ ‖w‖ → χ w = 0 := fun w hw => by
    by_contra hne
    have hm' : w ∈ Function.support χ := hne
    have hball : w ∈ Metric.ball (0 : ℂ) 3 := χ.support_eq ▸ hm'
    simp only [Metric.mem_ball, dist_zero_right] at hball
    linarith
  have hχ_h : ∀ w, (χ w : ℂ) * h w = h w := by
    intro w
    by_cases hw : ‖w‖ < 2
    · rw [hχ_one w hw.le, Complex.ofReal_one, one_mul]
    · rw [hsupp w (not_lt.mp hw), mul_zero]
  -- Pick a sequence φ_n ∈ 𝓢(ℂ, ℂ) converging to h in L^2
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ φ : 𝓢(ℂ, ℂ), dist (h2.toLp h) (SchwartzMap.toLpCLM ℂ ℂ 2 volume φ) < 1 / (n + 1 : ℝ) :=
    fun n => by
      obtain ⟨y, ⟨φ, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp (hdense (h2.toLp h)) (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨φ, hlt⟩
  choose φ hφ using hex
  -- Define g_n := χ • φ_n ∈ 𝓢(ℂ, ℂ)
  let g : ℕ → 𝓢(ℂ, ℂ) := fun n =>
    HasCompactSupport.toSchwartzMap
      (f := fun w => (χ w : ℂ) * φ n w)
      ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
      ((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (φ n).smooth')
  have hg_apply : ∀ n w, g n w = (χ w : ℂ) * φ n w := fun _ _ => rfl
  -- Show ‖g n - h‖_{L^2} → 0
  have hg_L2_dist : ∀ n, eLpNorm (fun w => g n w - h w) 2 volume ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hpt : ∀ w, ‖g n w - h w‖ ≤ ‖φ n w - h w‖ := by
      intro w
      conv_lhs => rw [hg_apply, ← hχ_h w, ← mul_sub, norm_mul, Complex.norm_real]
      calc ‖χ w‖ * ‖φ n w - h w‖ ≤ 1 * ‖φ n w - h w‖ :=
            mul_le_mul_of_nonneg_right (hχ_le w) (norm_nonneg _)
        _ = ‖φ n w - h w‖ := one_mul _
    calc eLpNorm (fun w => g n w - h w) 2 volume
        ≤ eLpNorm (fun w => φ n w - h w) 2 volume :=
          eLpNorm_mono (fun w => hpt w)
      _ = eLpNorm (fun w => (SchwartzMap.toLpCLM ℂ ℂ 2 volume (φ n) : ℂ → ℂ) w - (h2.toLp h : ℂ → ℂ) w) 2 volume := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [(φ n).coeFn_toLp 2 volume, h2.coeFn_toLp] with w hw1 hw2
          simp only [SchwartzMap.toLpCLM_apply]
          rw [hw1, hw2]
      _ = ENNReal.ofReal (dist (h2.toLp h) (SchwartzMap.toLpCLM ℂ ℂ 2 volume (φ n))) := by
          rw [dist_comm, Lp.dist_edist, ENNReal.ofReal_toReal (edist_ne_top _ _), Lp.edist_def]
          rfl
      _ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := ENNReal.ofReal_le_ofReal (hφ n).le
  -- Show ‖g n - h‖_{L^1} → 0 using Cauchy-Schwarz on ball 0 3
  have hvol3_lt : volume (Metric.ball (0 : ℂ) 3) < ⊤ := measure_ball_lt_top
  have hg_L1 : ∀ n, ∫⁻ w, ‖g n w - h w‖ₑ ≤
      (volume (Metric.ball (0 : ℂ) 3)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hsupp_diff : ∀ w, w ∉ Metric.ball (0 : ℂ) 3 → g n w - h w = 0 := by
      intro w hw
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hw
      rw [hg_apply, hχ_zero w hw, Complex.ofReal_zero, zero_mul, hsupp w (by linarith), sub_zero]
    have hrewrite : ∫⁻ w, ‖g n w - h w‖ₑ =
        ∫⁻ w, (Metric.ball (0 : ℂ) 3).indicator (fun _ => (1 : ℝ≥0∞)) w * ‖g n w - h w‖ₑ := by
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ Metric.ball (0 : ℂ) 3
      · simp [hw]
      · simp [hw, hsupp_diff w hw]
    rw [hrewrite]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume HolderConjugate.two_two
      (f := (Metric.ball (0 : ℂ) 3).indicator (fun _ => (1 : ℝ≥0∞)))
      (g := fun w => ‖g n w - h w‖ₑ)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator Metric.isOpen_ball.measurableSet).aemeasurable
      (((g n).continuous.measurable.sub hm).enorm.aemeasurable)
    refine hcs.trans ?_
    have h1 : (∫⁻ w, ((Metric.ball (0 : ℂ) 3).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        (volume (Metric.ball (0 : ℂ) 3)) ^ (1 / 2 : ℝ) := by
      congr 1
      have hsq : ∀ w, ((Metric.ball (0 : ℂ) 3).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ (2 : ℝ) =
          (Metric.ball (0 : ℂ) 3).indicator (fun _ => (1 : ℝ≥0∞)) w := by
        intro w; by_cases hw : w ∈ Metric.ball (0 : ℂ) 3 <;> simp [hw]
      simp_rw [hsq]
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [h1]
    have h2' : (∫⁻ w, ‖g n w - h w‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm (fun w => g n w - h w) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      norm_num
    rw [h2']
    gcongr
    exact hg_L2_dist n
  -- Hence h is integrable and 𝓕 (g n) x → 𝓕 h x pointwise
  have hh_int : Integrable h volume := by
    have h0 := hg_L1 0
    have hdiff_int : Integrable (fun w => g 0 w - h w) volume :=
      ⟨((g 0).continuous.measurable.sub hm).aestronglyMeasurable,
       lt_of_le_of_lt h0 (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol3_lt.ne) ENNReal.ofReal_lt_top)⟩
    have := (g 0).integrable.sub hdiff_int
    exact this.congr (Filter.Eventually.of_forall fun w => by simp)
  have hconv : ∀ x : ℂ, Tendsto (fun n => ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (‖𝓕 h x‖ₑ ^ (2 : ℝ))) := by
    intro x
    have hpt : Tendsto (fun n => 𝓕 (g n) x) atTop (𝓝 (𝓕 h x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Cvol : ℝ := ((volume (Metric.ball (0 : ℂ) 3)) ^ (1 / 2 : ℝ)).toReal
      have hCvol_nn : 0 ≤ Cvol := ENNReal.toReal_nonneg
      obtain ⟨N, hN⟩ := exists_nat_gt ((Cvol + 1) / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hsub : 𝓕 (g n) x - 𝓕 h x =
          𝓕 (fun w => g n w - h w) x := by
        rw [SchwartzMap.fourier_coe]
        simp only [fourier_eq]
        have hint_char : ∀ {u : ℂ → ℂ}, Integrable u volume →
            Integrable (fun v : ℂ => fourierChar (-inner ℝ v x) • u v) volume := by
          intro u hu
          refine hu.norm.mono' ?_ ?_
          · exact ((continuous_fourierChar.comp (continuous_neg.comp
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable.smul
              hu.aestronglyMeasurable)
          · filter_upwards with v; simp [Circle.smul_def, Circle.norm_coe]
        rw [← integral_sub (hint_char (g n).integrable) (hint_char hh_int)]
        congr 1; ext w; simp [smul_sub]
      rw [hsub]
      have hle1 : ‖𝓕 (fun w => g n w - h w) x‖ ≤ ∫ w, ‖g n w - h w‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      have hle2 : ∫ w, ‖g n w - h w‖ ≤ Cvol * (1 / (n + 1 : ℝ)) := by
        have hint_diff : Integrable (fun w => g n w - h w) volume := (g n).integrable.sub hh_int
        rw [integral_norm_eq_lintegral_enorm hint_diff.aestronglyMeasurable]
        have hfin : (volume (Metric.ball (0 : ℂ) 3)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (n + 1 : ℝ)) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol3_lt.ne).ne ENNReal.ofReal_ne_top
        calc (∫⁻ w, ‖g n w - h w‖ₑ).toReal
            ≤ ((volume (Metric.ball (0 : ℂ) 3)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (n + 1 : ℝ))).toReal :=
              ENNReal.toReal_mono hfin (hg_L1 n)
          _ = Cvol * (1 / (n + 1 : ℝ)) := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hn1 : (Cvol + 1) / ε < (n + 1 : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hlt : Cvol * (1 / (n + 1 : ℝ)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have h1 : Cvol + 1 < (n + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hn1
        linarith
      exact lt_of_le_of_lt (hle1.trans hle2) hlt
    exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
      ((continuous_enorm.tendsto _).comp hpt)
  -- Apply Fatou's lemma + SchwartzMap.integral_norm_sq_fourier
  have hfatou : ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ (2 : ℝ) ≤
      liminf (fun n => ∫⁻ x : ℂ, ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ)) atTop := by
    have heq : (fun x : ℂ => ‖𝓕 h x‖ₑ ^ (2 : ℝ)) =
        fun x => liminf (fun n => ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ)) atTop := by
      ext x; exact (hconv x).liminf_eq.symm
    rw [heq]
    refine lintegral_liminf_le fun n => ?_
    have hcont : Continuous (fun x : ℂ => 𝓕 (g n) x) :=
      VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ (g n).integrable
    exact hcont.measurable.enorm.pow_const (2 : ℝ)
  have hplanch : ∀ n, ∫⁻ x : ℂ, ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ) =
      ∫⁻ w : ℂ, ‖g n w‖ₑ ^ (2 : ℝ) := by
    intro n
    have h1 := SchwartzMap.integral_norm_sq_fourier (g n)
    have hL : ∫⁻ x : ℂ, ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x : ℂ, ‖𝓕 (g n) x‖ ^ 2) := by
      have hnn : 0 ≤ᵐ[volume] (fun x : ℂ => ‖𝓕 (g n) x‖ ^ 2) := Filter.Eventually.of_forall fun _ => sq_nonneg _
      have hint : Integrable (fun x : ℂ => ‖𝓕 (g n) x‖ ^ 2) volume :=
        ((𝓕 (g n)).memLp 2 volume).integrable_norm_pow (by norm_num)
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      refine lintegral_congr fun x => ?_
      change ‖𝓕 (g n) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖𝓕 (g n) x‖ ^ 2)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
    have hR : ∫⁻ w : ℂ, ‖g n w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ w : ℂ, ‖g n w‖ ^ 2) := by
      have hnn : 0 ≤ᵐ[volume] (fun w : ℂ => ‖g n w‖ ^ 2) := Filter.Eventually.of_forall fun _ => sq_nonneg _
      have hint : Integrable (fun w : ℂ => ‖g n w‖ ^ 2) volume :=
        ((g n).memLp 2 volume).integrable_norm_pow (by norm_num)
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      refine lintegral_congr fun w => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
    rw [hL, hR, h1]
  simp_rw [hplanch] at hfatou
  -- Finally, liminf ∫⁻ ‖g n‖^2 ≤ ∫⁻ ‖h‖^2 because eLpNorm (g n - h) 2 → 0
  have htri1 : ∀ n, eLpNorm (g n) 2 volume ≤ eLpNorm h 2 volume + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    calc eLpNorm (g n) 2 volume
        = eLpNorm (fun w => h w + (g n w - h w)) 2 volume := by congr 1; ext w; ring
      _ ≤ eLpNorm h 2 volume + eLpNorm (fun w => g n w - h w) 2 volume :=
          eLpNorm_add_le h2.aestronglyMeasurable (((g n).continuous.measurable.sub hm).aestronglyMeasurable) one_le_two
      _ ≤ eLpNorm h 2 volume + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by gcongr; exact hg_L2_dist n
  have hlim_rhs : liminf (fun n => ∫⁻ w : ℂ, ‖g n w‖ₑ ^ (2 : ℝ)) atTop ≤ ∫⁻ w : ℂ, ‖h w‖ₑ ^ (2 : ℝ) := by
    have hpow : ∀ f : ℂ → ℂ, ∫⁻ w : ℂ, ‖f w‖ₑ ^ (2 : ℝ) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
      intro f
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    simp_rw [hpow]
    have hupper : Tendsto (fun n : ℕ => (eLpNorm h 2 volume + ENNReal.ofReal (1 / (n + 1 : ℝ))) ^ (2 : ℝ)) atTop
        (𝓝 ((eLpNorm h 2 volume) ^ (2 : ℝ))) := by
      have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hadd := (tendsto_const_nhds (x := eLpNorm h 2 volume)).add hzero
      rw [add_zero] at hadd
      exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp hadd
    rw [← hupper.liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ENNReal.rpow_le_rpow (htri1 n) (by norm_num))
  exact hfatou.trans hlim_rhs

/-- Elementary Hausdorff-Young inequality on `ball 0 2`: for `1 < q < 2` and `q' = q / (q - 1)`,
if `h` is supported in `ball 0 2` with `∫⁻ ‖h‖^q = 1`, then
`∫⁻ ‖𝓕 h‖^{q'} ≤ 4 * q' * 2^{q' - 2} / (q' - 2)`. -/
lemma hausdorff_young_unit {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {h : ℂ → ℂ} (hm : Measurable h) (hsupp : ∀ w, 2 ≤ ‖w‖ → h w = 0)
    (hnorm1 : ∫⁻ w : ℂ, ‖h w‖ₑ ^ q = 1) :
    let q' := q / (q - 1)
    ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ q' ≤
      ENNReal.ofReal (4 * q' * (2 : ℝ) ^ (q' - 2) / (q' - 2)) := by
  intro q'
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hq'2 : 2 < q' := by
    dsimp [q']
    rw [lt_div_iff₀ hqm1]
    linarith
  have hq'0 : 0 < q' := by linarith
  have hconj : (q - 1) * (q' - 2) = 2 - q := by
    dsimp [q']
    field_simp [hqm1.ne']
    ring
  -- First note h is integrable since supported in ball 0 2 and L^q-norm = 1
  have hh_int : Integrable h volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∀ w : ℂ, ‖h w‖ₑ ≤ (Metric.ball (0 : ℂ) 2).indicator (fun _ => (1 : ℝ≥0∞)) w + ‖h w‖ₑ ^ q := by
      intro w
      by_cases hw : ‖w‖ < 2
      · rw [indicator_of_mem (by simpa using hw)]
        by_cases h1 : ‖h w‖ ≤ 1
        · calc ‖h w‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
            _ ≤ 1 + ‖h w‖ₑ ^ q := le_self_add
        · have hge1 : (1 : ℝ) ≤ ‖h w‖ := le_of_not_ge h1
          have hpow : ‖h w‖ₑ ≤ ‖h w‖ₑ ^ q := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
            apply ENNReal.ofReal_le_ofReal
            calc ‖h w‖ = ‖h w‖ ^ (1 : ℝ) := (rpow_one _).symm
              _ ≤ ‖h w‖ ^ q := rpow_le_rpow_of_exponent_le hge1 hq1.le
          exact hpow.trans le_add_self
      · rw [hsupp w (not_lt.mp hw)]; simp
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_left (measurable_const.indicator Metric.isOpen_ball.measurableSet),
        lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul, Measure.restrict_apply_univ, hnorm1]
    exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, ENNReal.one_lt_top⟩
  have hcont_F : Continuous (fun x : ℂ => 𝓕 h x) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hh_int
  -- Layer-cake representation of ∫⁻ ‖𝓕 h‖^{q'}
  have hlayer : ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ q' =
      ENNReal.ofReal q' * ∫⁻ lam in Ioi (0 : ℝ),
        volume {x : ℂ | lam < ‖𝓕 h x‖} * ENNReal.ofReal (lam ^ (q' - 1)) := by
    have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul volume
      (f := fun x : ℂ => ‖𝓕 h x‖)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hcont_F.norm.measurable.aemeasurable hq'0
    rw [← h1]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'0.le]
  rw [hlayer]
  -- For each lam > 0, split h = h1 + h2 at threshold t = (lam / 2)^(-(q - 1)⁻¹)
  have htail : ∀ lam ∈ Ioi (0 : ℝ),
      volume {x : ℂ | lam < ‖𝓕 h x‖} ≤
        ENNReal.ofReal (4 * lam ^ (-2 : ℝ)) *
          ∫⁻ w : ℂ, (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0) := by
    intro lam hlam
    have hlam0 : 0 < lam := hlam
    set t : ℝ := (lam / 2) ^ (-(q - 1)⁻¹)
    have ht0 : 0 < t := rpow_pos_of_pos (by linarith) _
    have ht_pow : t ^ (1 - q) = lam / 2 := by
      dsimp [t]
      rw [← rpow_mul (by linarith : 0 ≤ lam / 2)]
      have hexp : -(q - 1)⁻¹ * (1 - q) = 1 := by field_simp [hqm1.ne']; ring
      rw [hexp, rpow_one]
    let h1 : ℂ → ℂ := fun w => if t < ‖h w‖ then h w else 0
    let h2 : ℂ → ℂ := fun w => if ‖h w‖ ≤ t then h w else 0
    have hm1 : Measurable h1 := hm.ite (measurableSet_lt measurable_const hm.norm) measurable_const
    have hm2 : Measurable h2 := hm.ite (measurableSet_le hm.norm measurable_const) measurable_const
    have hsplit_pt : ∀ w, h w = h1 w + h2 w := by
      intro w; dsimp [h1, h2]; split_ifs <;> try simp
      · linarith
      · linarith
    have hh1_le : ∀ w, ‖h1 w‖ₑ ≤ ENNReal.ofReal (lam / 2) * ‖h w‖ₑ ^ q := by
      intro w
      dsimp [h1]
      split_ifs with hlt
      · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
            ← ENNReal.ofReal_mul (by linarith)]
        apply ENNReal.ofReal_le_ofReal
        have h1m : ‖h w‖ ^ (1 - q) ≤ t ^ (1 - q) :=
          rpow_le_rpow_of_nonpos ht0 hlt.le (by linarith)
        calc ‖h w‖ = ‖h w‖ ^ (1 - q) * ‖h w‖ ^ q := by
              rw [← rpow_add (lt_trans ht0 hlt), sub_add_cancel, rpow_one]
          _ ≤ t ^ (1 - q) * ‖h w‖ ^ q := mul_le_mul_of_nonneg_right h1m (rpow_nonneg (norm_nonneg _) _)
          _ = (lam / 2) * ‖h w‖ ^ q := by rw [ht_pow]
      · simp
    have hh1_lint : ∫⁻ w : ℂ, ‖h1 w‖ₑ ≤ ENNReal.ofReal (lam / 2) := by
      calc ∫⁻ w : ℂ, ‖h1 w‖ₑ
          ≤ ∫⁻ w : ℂ, ENNReal.ofReal (lam / 2) * ‖h w‖ₑ ^ q := lintegral_mono hh1_le
        _ = ENNReal.ofReal (lam / 2) * ∫⁻ w : ℂ, ‖h w‖ₑ ^ q := lintegral_const_mul _ (hm.enorm.pow_const q)
        _ = ENNReal.ofReal (lam / 2) := by rw [hnorm1, mul_one]
    have hh1_int : Integrable h1 volume :=
      ⟨hm1.aestronglyMeasurable, lt_of_le_of_lt hh1_lint ENNReal.ofReal_lt_top⟩
    have hh2_int : Integrable h2 volume := by
      have : h2 = fun w => h w - h1 w := by ext w; rw [hsplit_pt w]; ring
      rw [this]; exact hh_int.sub hh1_int
    have hh2_L2 : MemLp h2 2 volume := by
      refine ⟨hm2.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      have hbd : ∀ w : ℂ, ‖h2 w‖ₑ ^ (2 : ℝ) ≤ (Metric.ball (0 : ℂ) 2).indicator (fun _ => ENNReal.ofReal (t ^ 2)) w := by
        intro w
        by_cases hw : ‖w‖ < 2
        · rw [indicator_of_mem (by simpa using hw)]
          have h2le : ‖h2 w‖ ≤ t := by dsimp [h2]; split_ifs with hle; exact hle; simp [ht0.le]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg (h2 w)]) h2le)
        · have : h2 w = 0 := by dsimp [h2]; rw [hsupp w (not_lt.mp hw)]; simp
          simp [this]
      refine lt_of_le_of_lt (lintegral_mono hbd) ?_
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    have hF1_le : ∀ x : ℂ, ‖𝓕 h1 x‖ ≤ lam / 2 := by
      intro x
      have h1' := VectorFourier.norm_fourierIntegral_le_integral_norm fourierChar volume (innerₗ ℂ) h1 x
      have h2' : ∫ w : ℂ, ‖h1 w‖ ≤ lam / 2 := by
        rw [integral_norm_eq_lintegral_enorm hh1_int.aestronglyMeasurable]
        calc (∫⁻ w, ‖h1 w‖ₑ).toReal ≤ (ENNReal.ofReal (lam / 2)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hh1_lint
          _ = lam / 2 := ENNReal.toReal_ofReal (by linarith)
      exact h1'.trans h2'
    have hF_add : ∀ x : ℂ, 𝓕 h x = 𝓕 h1 x + 𝓕 h2 x := by
      intro x
      simp only [fourier_eq]
      have hint_char : ∀ {u : ℂ → ℂ}, Integrable u volume → Integrable (fun v : ℂ => fourierChar (-inner ℝ v x) • u v) volume := by
        intro u hu
        refine hu.norm.mono' ?_ ?_
        · exact ((continuous_fourierChar.comp (continuous_neg.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable.smul
            hu.aestronglyMeasurable)
        · filter_upwards with v; simp [Circle.smul_def, Circle.norm_coe]
      rw [← integral_add (hint_char hh1_int) (hint_char hh2_int)]
      congr 1; ext w; rw [hsplit_pt w, smul_add]
    have hsub : {x : ℂ | lam < ‖𝓕 h x‖} ⊆
        {x : ℂ | ENNReal.ofReal ((lam / 2) ^ 2) ≤ ‖𝓕 h2 x‖ₑ ^ (2 : ℝ)} := by
      intro x hx
      have hx' : lam < ‖𝓕 h x‖ := hx
      have hlt : lam / 2 < ‖𝓕 h2 x‖ := by
        have htri : ‖𝓕 h x‖ ≤ ‖𝓕 h1 x‖ + ‖𝓕 h2 x‖ := by
          rw [hF_add x]; exact norm_add_le _ _
        linarith [hF1_le x, hx']
      rw [mem_setOf_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          rpow_two]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hlt.le)
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (volume : Measure ℂ))
      ((VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hh2_int).measurable.enorm.pow_const (2 : ℝ)).aemeasurable
      (ENNReal.ofReal ((lam / 2) ^ 2))
    have hplanch := plancherel_ball hm2 (fun w hw => by dsimp [h2]; rw [hsupp w hw]; simp) hh2_L2
    have hlam2_pos : 0 < (lam / 2) ^ 2 := by positivity
    have hinv_eq : (ENNReal.ofReal ((lam / 2) ^ 2))⁻¹ = ENNReal.ofReal (4 * lam ^ (-2 : ℝ)) := by
      rw [← ENNReal.ofReal_inv_of_pos hlam2_pos]
      congr 1
      rw [rpow_neg hlam0.le, rpow_two]
      field_simp [hlam0.ne']
      norm_num
    have hle_m : volume {x : ℂ | ENNReal.ofReal ((lam / 2) ^ 2) ≤ ‖𝓕 h2 x‖ₑ ^ (2 : ℝ)} ≤
        ENNReal.ofReal (4 * lam ^ (-2 : ℝ)) * ∫⁻ w : ℂ, ‖h2 w‖ₑ ^ (2 : ℝ) := by
      rw [← hinv_eq, ← ENNReal.div_eq_inv_mul]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hlam2_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmarkov.trans hplanch)
    refine (measure_mono hsub).trans (hle_m.trans ?_)
    gcongr with w
    dsimp [h2]
    split_ifs <;> simp
  -- Substitute htail into layer-cake and swap integrals by Tonelli
  have hbound1 : ENNReal.ofReal q' * ∫⁻ lam in Ioi (0 : ℝ),
        volume {x : ℂ | lam < ‖𝓕 h x‖} * ENNReal.ofReal (lam ^ (q' - 1)) ≤
      ENNReal.ofReal (4 * q') * ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ w : ℂ,
        (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ) else 0) := by
    rw [show 4 * q' = q' * 4 by ring, ENNReal.ofReal_mul hq'0.le, mul_assoc]
    gcongr
    have hmeas_inner : Measurable fun lam : ℝ => ∫⁻ w : ℂ,
        (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ) else 0) :=
      Measurable.lintegral_prod_right' (Measurable.ite
        (measurableSet_le (hm.norm.comp measurable_snd)
          ((measurable_fst.div_const 2).pow_const (-(q - 1)⁻¹)))
        ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (q' - 3))).mul
          ((hm.enorm.comp measurable_snd).pow_const (2 : ℝ)))
        measurable_const)
    rw [← lintegral_const_mul (ENNReal.ofReal 4) hmeas_inner]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun lam hlam => ?_)
    have ht := htail lam hlam
    have hlam0 : 0 < lam := hlam
    calc volume {x : ℂ | lam < ‖𝓕 h x‖} * ENNReal.ofReal (lam ^ (q' - 1))
        ≤ (ENNReal.ofReal (4 * lam ^ (-2 : ℝ)) *
            ∫⁻ w : ℂ, (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0)) *
            ENNReal.ofReal (lam ^ (q' - 1)) := by gcongr
      _ = ENNReal.ofReal 4 * (ENNReal.ofReal (lam ^ (q' - 3)) *
            ∫⁻ w : ℂ, (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          have hmul : ENNReal.ofReal (lam ^ (-2 : ℝ)) * ENNReal.ofReal (lam ^ (q' - 1)) =
              ENNReal.ofReal (lam ^ (q' - 3)) := by
            rw [← ENNReal.ofReal_mul (rpow_nonneg hlam0.le _), ← rpow_add hlam0]
            ring_nf
          calc ENNReal.ofReal 4 * ENNReal.ofReal (lam ^ (-2 : ℝ)) *
                (∫⁻ w : ℂ, if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0) *
                ENNReal.ofReal (lam ^ (q' - 1))
              = ENNReal.ofReal 4 * ((ENNReal.ofReal (lam ^ (-2 : ℝ)) * ENNReal.ofReal (lam ^ (q' - 1))) *
                (∫⁻ w : ℂ, if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0)) := by ring
            _ = ENNReal.ofReal 4 * (ENNReal.ofReal (lam ^ (q' - 3)) *
                (∫⁻ w : ℂ, if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ‖h w‖ₑ ^ (2 : ℝ) else 0)) := by rw [hmul]
      _ = ENNReal.ofReal 4 * ∫⁻ w : ℂ,
            (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ) else 0) := by
          congr 1
          rw [← lintegral_const_mul _ (Measurable.ite
            (measurableSet_le hm.norm measurable_const) (hm.enorm.pow_const (2 : ℝ)) measurable_const)]
          refine lintegral_congr fun w => ?_
          split_ifs <;> simp
  refine hbound1.trans ?_
  -- Swap integrals via Tonelli
  have hmeas_prod : Measurable (fun p : ℝ × ℂ =>
      if ‖h p.2‖ ≤ (p.1 / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (p.1 ^ (q' - 3)) * ‖h p.2‖ₑ ^ (2 : ℝ) else 0) :=
    Measurable.ite
      (measurableSet_le (hm.norm.comp measurable_snd)
        ((measurable_fst.div_const 2).pow_const (-(q - 1)⁻¹)))
      ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const (q' - 3))).mul
        ((hm.enorm.comp measurable_snd).pow_const (2 : ℝ)))
      measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  -- Evaluate the inner lam-integral for each w : ℂ
  have hinner : ∀ w : ℂ,
      (∫⁻ lam in Ioi (0 : ℝ),
        if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ) else 0) =
      ENNReal.ofReal ((2 : ℝ) ^ (q' - 2) / (q' - 2)) * ‖h w‖ₑ ^ q := by
    intro w
    by_cases hw0 : h w = 0
    · simp [hw0, hq0]
    · have hnw0 : 0 < ‖h w‖ := norm_pos_iff.mpr hw0
      set B : ℝ := 2 * ‖h w‖ ^ (-(q - 1))
      have hB0 : 0 < B := by positivity
      have hiff : ∀ lam ∈ Ioi (0 : ℝ),
          ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) ↔ lam ≤ B := by
        intro lam hlam
        have hlam0 : 0 < lam := hlam
        constructor
        · intro hle
          have h1 : ((lam / 2) ^ (-(q - 1)⁻¹)) ^ (-(q - 1)) ≤ ‖h w‖ ^ (-(q - 1)) :=
            rpow_le_rpow_of_nonpos hnw0 hle (by linarith)
          rw [← rpow_mul (by linarith : 0 ≤ lam / 2),
              show -(q - 1)⁻¹ * -(q - 1) = 1 by field_simp [hqm1.ne'], rpow_one] at h1
          dsimp [B]; linarith
        · intro hle
          have h1 : lam / 2 ≤ ‖h w‖ ^ (-(q - 1)) := by dsimp [B] at hle; linarith
          have h2 : (‖h w‖ ^ (-(q - 1))) ^ (-(q - 1)⁻¹) ≤ (lam / 2) ^ (-(q - 1)⁻¹) :=
            rpow_le_rpow_of_nonpos (by linarith) h1 (neg_nonpos.mpr (inv_nonneg.mpr hqm1.le))
          rw [← rpow_mul hnw0.le,
              show -(q - 1) * -(q - 1)⁻¹ = 1 by field_simp [hqm1.ne'], rpow_one] at h2
          exact h2
      have hcongr : ∀ lam ∈ Ioi (0 : ℝ),
          (if ‖h w‖ ≤ (lam / 2) ^ (-(q - 1)⁻¹) then ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ) else 0) =
          (Ioc (0 : ℝ) B).indicator (fun lam => ENNReal.ofReal (lam ^ (q' - 3)) * ‖h w‖ₑ ^ (2 : ℝ)) lam := by
        intro lam hlam
        by_cases hle : lam ≤ B
        · rw [if_pos ((hiff lam hlam).mpr hle), indicator_of_mem (show lam ∈ Ioc (0 : ℝ) B from ⟨hlam, hle⟩)]
        · rw [if_neg (fun h => hle ((hiff lam hlam).mp h)), indicator_of_notMem (fun h => hle h.2)]
      have hsubB : Ioc (0 : ℝ) B ⊆ Ioi (0 : ℝ) := fun lam h => h.1
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          setLIntegral_indicator measurableSet_Ioc,
          inter_eq_left.mpr hsubB]
      rw [lintegral_mul_const (‖h w‖ₑ ^ (2 : ℝ)) (f := fun a : ℝ => ENNReal.ofReal (a ^ (q' - 3)))
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (q' - 3)))]
      have hint_lam : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (lam ^ (q' - 3)) =
          ENNReal.ofReal (B ^ (q' - 2) / (q' - 2)) := by
        have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) B)] (fun lam : ℝ => lam ^ (q' - 3)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
          exact rpow_nonneg hlam.1.le _
        have hint : IntervalIntegrable (fun lam : ℝ => lam ^ (q' - 3)) volume 0 B :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
            ← intervalIntegral.integral_of_le hB0.le,
            integral_rpow (Or.inl (by linarith))]
        rw [zero_rpow (by linarith), sub_zero]
        congr 2 <;> ring
      rw [hint_lam, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [B]
      rw [mul_rpow (by norm_num) (rpow_nonneg hnw0.le _),
          ← rpow_mul hnw0.le]
      have hexp : -(q - 1) * (q' - 2) + 2 = q := by linarith [hconj]
      calc (2 : ℝ) ^ (q' - 2) * ‖h w‖ ^ (-(q - 1) * (q' - 2)) / (q' - 2) * ‖h w‖ ^ (2 : ℝ)
          = ((2 : ℝ) ^ (q' - 2) / (q' - 2)) * (‖h w‖ ^ (-(q - 1) * (q' - 2)) * ‖h w‖ ^ (2 : ℝ)) := by ring
        _ = ((2 : ℝ) ^ (q' - 2) / (q' - 2)) * ‖h w‖ ^ q := by rw [← rpow_add hnw0, hexp]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (hm.enorm.pow_const q), hnorm1, mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  ring

/-- Scaled Hausdorff-Young on `ball 0 2`. -/
lemma hausdorff_young_ball {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {h : ℂ → ℂ} (hm : Measurable h) (hsupp : ∀ w, 2 ≤ ‖w‖ → h w = 0)
    (hfin : ∫⁻ w : ℂ, ‖h w‖ₑ ^ q < ⊤) :
    let q' := q / (q - 1)
    ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ q' ≤
      ENNReal.ofReal (4 * q' * (2 : ℝ) ^ (q' - 2) / (q' - 2)) * (∫⁻ w : ℂ, ‖h w‖ₑ ^ q) ^ (q' / q) := by
  intro q'
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  set I : ℝ≥0∞ := ∫⁻ w : ℂ, ‖h w‖ₑ ^ q
  by_cases hI0 : I = 0
  · have hae : (fun w : ℂ => ‖h w‖ₑ ^ q) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (hm.enorm.pow_const q)).mp hI0
    have hh0 : h =ᵐ[volume] 0 := by
      filter_upwards [hae] with w hw
      simp only [Pi.zero_apply] at hw ⊢
      have : ‖h w‖ₑ = 0 := by
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hq0.le |> ne_of_gt) hw
      exact norm_eq_zero.mp (enorm_eq_zero.mp this |> fun hz => by simpa using hz)
    have hF0 : ∀ x : ℂ, 𝓕 h x = 0 := by
      intro x
      simp only [fourier_eq, VectorFourier.fourierIntegral]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hh0] with w hw
      simp [hw]
    simp [hF0, ENNReal.zero_rpow_of_pos hq'0]
  · have hIpos : 0 < I.toReal := ENNReal.toReal_pos hI0 hfin.ne
    set c : ℝ := I.toReal ^ (-(1 / q))
    have hc0 : 0 < c := rpow_pos_of_pos hIpos _
    let h' : ℂ → ℂ := fun w => (c : ℂ) * h w
    have hm' : Measurable h' := measurable_const.mul hm
    have hsupp' : ∀ w, 2 ≤ ‖w‖ → h' w = 0 := fun w hw => by simp [h', hsupp w hw]
    have hnorm1 : ∫⁻ w : ℂ, ‖h' w‖ₑ ^ q = 1 := by
      have hpt : ∀ w, ‖h' w‖ₑ ^ q = ENNReal.ofReal (c ^ q) * ‖h w‖ₑ ^ q := by
        intro w
        dsimp [h']
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            enorm_ofReal_nonneg hc0.le,
            ENNReal.ofReal_rpow_of_nonneg hc0.le hq0.le]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (hm.enorm.pow_const q)]
      have hcq : c ^ q = I.toReal⁻¹ := by
        dsimp [c]
        rw [← rpow_mul hIpos.le,
            show -(1 / q) * q = -1 by field_simp [hq0.ne'], rpow_neg_one]
      change ENNReal.ofReal (c ^ q) * I = 1
      rw [hcq]
      conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hfin.ne]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hIpos.le), inv_mul_cancel₀ hIpos.ne', ENNReal.ofReal_one]
    have hunit := hausdorff_young_unit hq1 hq2 hm' hsupp' hnorm1
    have hF_scale : ∀ x : ℂ, 𝓕 h' x = (c : ℂ) * 𝓕 h x := by
      intro x
      simp only [fourier_eq, h']
      rw [← integral_const_mul]
      congr 1; ext w
      simp [Circle.smul_def, mul_left_comm]
    have hptF : ∀ x : ℂ, ‖𝓕 h' x‖ₑ ^ q' =
        ENNReal.ofReal (c ^ q') * ‖𝓕 h x‖ₑ ^ q' := by
      intro x
      rw [hF_scale x, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq'0.le,
          enorm_ofReal_nonneg hc0.le,
          ENNReal.ofReal_rpow_of_nonneg hc0.le hq'0.le]
    dsimp only at hunit
    change (∫⁻ x : ℂ, ‖𝓕 h' x‖ₑ ^ q') ≤ _ at hunit
    simp_rw [hptF] at hunit
    rw [lintegral_const_mul _ (by
      -- Measurability of ‖𝓕 h‖ₑ^q'
      have hh'_int : Integrable h' volume := by
        -- Use finiteness of ∫⁻ ‖h'‖ₑ^q = 1 on ball 0 2
        refine ⟨hm'.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hle : ∀ w : ℂ, ‖h' w‖ₑ ≤ (Metric.ball (0 : ℂ) 2).indicator (fun _ => (1 : ℝ≥0∞)) w + ‖h' w‖ₑ ^ q := by
          intro w
          by_cases hw : ‖w‖ < 2
          · rw [indicator_of_mem (by simpa using hw)]
            by_cases h1 : ‖h' w‖ ≤ 1
            · exact (by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1 : ‖h' w‖ₑ ≤ 1).trans le_self_add
            · have hge1 : 1 ≤ ‖h' w‖ := le_of_not_ge h1
              have hp : ‖h' w‖ₑ ≤ ‖h' w‖ₑ ^ q := by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
                exact ENNReal.ofReal_le_ofReal (by calc ‖h' w‖ = ‖h' w‖ ^ (1 : ℝ) := (rpow_one _).symm
                  _ ≤ ‖h' w‖ ^ q := rpow_le_rpow_of_exponent_le hge1 hq1.le)
              exact hp.trans le_add_self
          · rw [hsupp' w (not_lt.mp hw)]; simp
        refine lt_of_le_of_lt (lintegral_mono hle) ?_
        rw [lintegral_add_left (measurable_const.indicator Metric.isOpen_ball.measurableSet),
            lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul, Measure.restrict_apply_univ, hnorm1]
        exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, ENNReal.one_lt_top⟩
      have hh_int : Integrable h volume := by
        have heq : h = fun w => ((c⁻¹ : ℝ) : ℂ) * h' w := by
          ext w; dsimp [h']; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0.ne',
            Complex.ofReal_one, one_mul]
        rw [heq]; exact hh'_int.const_mul _
      exact (VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hh_int).measurable.enorm.pow_const q')] at hunit
    have hcq'_pos : 0 < c ^ q' := rpow_pos_of_pos hc0 _
    have hinv : (ENNReal.ofReal (c ^ q'))⁻¹ = I ^ (q' / q) := by
      rw [← ENNReal.ofReal_inv_of_pos hcq'_pos, ← ENNReal.ofReal_toReal hfin.ne,
          ENNReal.ofReal_rpow_of_nonneg hIpos.le (by positivity)]
      congr 1
      dsimp [c]
      rw [← rpow_mul hIpos.le, ← rpow_neg hIpos.le]
      congr 1
      ring
    calc ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ q'
        = (ENNReal.ofReal (c ^ q'))⁻¹ * (ENNReal.ofReal (c ^ q') * ∫⁻ x : ℂ, ‖𝓕 h x‖ₑ ^ q') := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcq'_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (c ^ q'))⁻¹ * ENNReal.ofReal (4 * q' * (2 : ℝ) ^ (q' - 2) / (q' - 2)) := by
          gcongr
      _ = ENNReal.ofReal (4 * q' * (2 : ℝ) ^ (q' - 2) / (q' - 2)) * I ^ (q' / q) := by
          rw [hinv, mul_comm]

/-- Main planar restriction bound on `ℂ` for measurable `f` with `‖f‖ ≤ 1`. -/
lemma planar_restriction_unit (p : ℝ) (hp : 4 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, Measurable f → (∀ w, ‖f w‖ ≤ 1) →
      eLpNorm (fun x : ℂ => ∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ x (uCirc θ) : ℝ) : ℂ)) * f (uCirc θ))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C := by
  set q : ℝ := p / (p - 2)
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hpm2]; linarith
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ hpm2]; linarith
  have hq' : q / (q - 1) = p / 2 := by
    dsimp [q]
    have hne : p - 2 ≠ 0 := hpm2.ne'
    field_simp [hne]
    ring
  have hKfin := kernel_Lq_lt_top hq1 hq2
  set Kq : ℝ := (∫⁻ ξ : ℂ, ENNReal.ofReal ((if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0) ^ q)).toReal
  have hKq_nn : 0 ≤ Kq := ENNReal.toReal_nonneg
  have hq'2 : 2 < p / 2 := by linarith
  set C_HY : ℝ := 4 * (p / 2) * (2 : ℝ) ^ (p / 2 - 2) / (p / 2 - 2)
  have hC_HY_pos : 0 < C_HY := by dsimp [C_HY]; positivity
  set C_dil : ℝ := (2 * π) ^ (2 : ℝ)
  have hC_dil_pos : 0 < C_dil := by dsimp [C_dil]; positivity
  set C : ℝ := (C_dil * C_HY * (Kq + 1) ^ ((p / 2) / q)) ^ (1 / p)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun f hf hfb => ?_⟩
  let E : ℂ → ℂ := fun x => ∫ θ in Ioo (-π) π,
      Complex.exp (Complex.I * ((inner ℝ x (uCirc θ) : ℝ) : ℂ)) * f (uCirc θ)
  have hH_norm_le : ∫⁻ ξ : ℂ, ‖sqKernel f ξ‖ₑ ^ q ≤
      ∫⁻ ξ : ℂ, ENNReal.ofReal ((if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0) ^ q) := by
    refine lintegral_mono fun ξ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_sqKernel_le hfb ξ) (by linarith))
  have hH_fin : ∫⁻ ξ : ℂ, ‖sqKernel f ξ‖ₑ ^ q < ⊤ := lt_of_le_of_lt hH_norm_le hKfin
  have hHY := hausdorff_young_ball hq1 hq2 (measurable_sqKernel hf) (fun w hw => sqKernel_eq_zero_of_ge hw) hH_fin
  rw [hq'] at hHY
  -- Relate ∫⁻ ‖E x‖^p to ∫⁻ ‖𝓕 (sqKernel f) y‖^(p/2) via change of variables y = -(2π)⁻¹ • x
  have hE_p : ∫⁻ x : ℂ, ‖E x‖ₑ ^ p =
      ENNReal.ofReal C_dil * ∫⁻ y : ℂ, ‖𝓕 (sqKernel f) y‖ₑ ^ (p / 2) := by
    have hsq_pt : ∀ x : ℂ, ‖E x‖ₑ ^ p = ‖𝓕 (sqKernel f) (-(2 * π)⁻¹ • x)‖ₑ ^ (p / 2) := by
      intro x
      have h1 := sq_extension_eq_fourierIntegral hf hfb x
      change (E x) ^ 2 = 𝓕 (sqKernel f) (-(2 * π)⁻¹ • x) at h1
      rw [← h1, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; norm_num; ring
    simp_rw [hsq_pt]
    have hne : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by
      have : (2 * π : ℝ) ≠ 0 := by positivity
      exact neg_ne_zero.mpr (inv_ne_zero this)
    -- Use lintegral_comp_mul / map_addHaar_smul
    have hmap : Measure.map (fun x : ℂ => (-(2 * π)⁻¹ : ℝ) • x) volume =
        ENNReal.ofReal C_dil • (volume : Measure ℂ) := by
      rw [Measure.map_addHaar_smul volume hne]
      congr 1
      have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      rw [hdim]
      congr 1
      rw [abs_of_nonneg (by positivity), neg_sq, inv_pow, inv_inv]
      dsimp [C_dil]
      norm_cast
    have hemb : MeasurableEmbedding (fun x : ℂ => (-(2 * π)⁻¹ : ℝ) • x) :=
      measurableEmbedding_const_smul₀ hne
    have hlin := lintegral_map' (μ := (volume : Measure ℂ)) (g := fun x : ℂ => (-(2 * π)⁻¹ : ℝ) • x)
      (f := fun y : ℂ => ‖𝓕 (sqKernel f) y‖ₑ ^ (p / 2))
      ((VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂
        (integrable_sqKernel hf hfb)).measurable.enorm.pow_const (p / 2)).aemeasurable
      hemb.measurable.aemeasurable
    rw [← hlin, hmap, lintegral_smul_measure, smul_eq_mul]
  -- Combine bounds
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, hE_p]
  have hKq_le : (∫⁻ ξ : ℂ, ‖sqKernel f ξ‖ₑ ^ q) ≤ ENNReal.ofReal (Kq + 1) := by
    calc ∫⁻ ξ : ℂ, ‖sqKernel f ξ‖ₑ ^ q
        ≤ ∫⁻ ξ : ℂ, ENNReal.ofReal ((if 0 < ‖ξ‖ ∧ ‖ξ‖ < 2 then 4 / (‖ξ‖ * sqrt (4 - ‖ξ‖ ^ 2)) else 0) ^ q) := hH_norm_le
      _ = ENNReal.ofReal Kq := (ENNReal.ofReal_toReal hKfin.ne).symm
      _ ≤ ENNReal.ofReal (Kq + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  have htot : ENNReal.ofReal C_dil * ∫⁻ y : ℂ, ‖𝓕 (sqKernel f) y‖ₑ ^ (p / 2) ≤
      ENNReal.ofReal (C_dil * C_HY * (Kq + 1) ^ ((p / 2) / q)) := by
    calc ENNReal.ofReal C_dil * ∫⁻ y : ℂ, ‖𝓕 (sqKernel f) y‖ₑ ^ (p / 2)
        ≤ ENNReal.ofReal C_dil * (ENNReal.ofReal C_HY * (∫⁻ ξ : ℂ, ‖sqKernel f ξ‖ₑ ^ q) ^ ((p / 2) / q)) := by
          gcongr
      _ ≤ ENNReal.ofReal C_dil * (ENNReal.ofReal C_HY * (ENNReal.ofReal (Kq + 1)) ^ ((p / 2) / q)) := by
          gcongr
      _ = ENNReal.ofReal (C_dil * C_HY * (Kq + 1) ^ ((p / 2) / q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ Kq + 1 by linarith) (by positivity : (0 : ℝ) ≤ (p / 2) / q),
              ← ENNReal.ofReal_mul hC_HY_pos.le, ← ENNReal.ofReal_mul hC_dil_pos.le, mul_assoc]
  calc (ENNReal.ofReal C_dil * ∫⁻ y : ℂ, ‖𝓕 (sqKernel f) y‖ₑ ^ (p / 2)) ^ (1 / p)
      ≤ (ENNReal.ofReal (C_dil * C_HY * (Kq + 1) ^ ((p / 2) / q))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htot (by positivity)
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

end PlanarRestriction

open PlanarRestriction MeasureTheory Set
open scoped ENNReal Real

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1.H1 := by
  intro p hp
  obtain ⟨C, hC, hcore⟩ := planar_restriction_unit p hp
  refine ⟨C, hC, fun g hg => ?_⟩
  let σ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map Subtype.val
  change eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) =>
      ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ)
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C * eLpNorm g ⊤ σ
  have hfin : eLpNorm g ⊤ σ ≠ ⊤ := hg.eLpNorm_lt_top.ne
  set M : ℝ := (eLpNorm g ⊤ σ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = eLpNorm g ⊤ σ := ENNReal.ofReal_toReal hfin
  by_cases hM0 : M = 0
  · have hg0 : eLpNorm g ⊤ σ = 0 := by rw [← hM_eq, hM0, ENNReal.ofReal_zero]
    have hae0 : g =ᵐ[σ] 0 := (eLpNorm_eq_zero_iff hg.aestronglyMeasurable (by simp)).mp hg0
    have hE0 : (fun x : EuclideanSpace ℝ (Fin 2) =>
        ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) = 0 := by
      ext x
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with w hw
      simp [hw]
    rw [hE0, eLpNorm_zero]
    exact bot_le
  · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    -- Replace g by a measurable representative bounded everywhere by M
    let g₁ : EuclideanSpace ℝ (Fin 2) → ℂ := hg.aestronglyMeasurable.mk g
    have hg₁_meas : Measurable g₁ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg₁_ae : g =ᵐ[σ] g₁ := hg.aestronglyMeasurable.ae_eq_mk
    have hae_bd : ∀ᵐ w ∂σ, ‖g w‖ ≤ M := by
      have h1 := ae_le_eLpNormEssSup (f := g) (μ := σ)
      rw [← eLpNorm_exponent_top] at h1
      filter_upwards [h1] with w hw
      have := ENNReal.toReal_mono hfin hw
      simpa [M] using this
    let f : ℂ → ℂ := fun z =>
      let val := ((M⁻¹ : ℝ) : ℂ) * g₁ (e2ToC.symm z)
      if ‖val‖ ≤ 1 then val else 0
    have hf_meas : Measurable f := by
      have hm0 : Measurable (fun z : ℂ => ((M⁻¹ : ℝ) : ℂ) * g₁ (e2ToC.symm z)) :=
        measurable_const.mul (hg₁_meas.comp e2ToC.symm.continuous.measurable)
      exact hm0.ite (measurableSet_le hm0.norm measurable_const) measurable_const
    have hf_bd : ∀ z, ‖f z‖ ≤ 1 := by
      intro z; dsimp [f]; split_ifs with h; exact h; simp
    have hgaef : (fun w => ((M : ℝ) : ℂ) * f (e2ToC w)) =ᵐ[σ] g := by
      filter_upwards [hg₁_ae, hae_bd] with w hw1 hw2
      dsimp only [f]
      rw [e2ToC.symm_apply_apply]
      have hnorm : ‖((M⁻¹ : ℝ) : ℂ) * g₁ w‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, norm_of_nonneg (inv_nonneg.mpr hMpos.le), ← hw1]
        exact (inv_mul_le_iff₀ hMpos).mpr (by simpa using hw2)
      rw [if_pos hnorm, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
          Complex.ofReal_one, one_mul, ← hw1]
    -- Rewrite the extension integral in terms of f on ℂ via e2ToC and uCirc
    have hE_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        (∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) =
        ((M : ℝ) : ℂ) * (∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ (e2ToC x) (uCirc θ) : ℝ) : ℂ)) *
            f (uCirc θ)) := by
      intro x
      have h1 : (∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ) =
          ((M : ℝ) : ℂ) * ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * f (e2ToC w) ∂σ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hgaef] with w hw
        rw [← hw]; ring
      rw [h1]
      congr 1
      have hinner : ∀ w : EuclideanSpace ℝ (Fin 2),
          inner ℝ x w = inner ℝ (e2ToC x) (e2ToC w) :=
        fun w => (e2ToC_inner x w).symm
      simp_rw [hinner]
      have h2 := integral_map (μ := σ) (φ := e2ToC)
        (f := fun z : ℂ => Complex.exp (Complex.I * ((inner ℝ (e2ToC x) z : ℝ) : ℂ)) * f z)
        e2ToC.continuous.measurable.aemeasurable
        ((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp (innerSL ℝ (e2ToC x)).continuous.measurable))).mul
          hf_meas).aestronglyMeasurable
      rw [← h2, toSphere_E2_map_e2ToC, toSphere_map_C_eq]
      have h3 := integral_map (μ := volume.restrict (Ioo (-π) π))
        (φ := uCirc)
        (f := fun z : ℂ => Complex.exp (Complex.I * ((inner ℝ (e2ToC x) z : ℝ) : ℂ)) * f z)
        measurable_uCirc.aemeasurable
        ((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp (innerSL ℝ (e2ToC x)).continuous.measurable))).mul
          hf_meas).aestronglyMeasurable
      exact h3
    simp_rw [hE_eq]
    have hsmul_eq : (fun x : EuclideanSpace ℝ (Fin 2) => ((M : ℝ) : ℂ) *
        ∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ (e2ToC x) (uCirc θ) : ℝ) : ℂ)) *
            f (uCirc θ)) =
      ((M : ℝ) : ℂ) • (fun x : EuclideanSpace ℝ (Fin 2) =>
        ∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ (e2ToC x) (uCirc θ) : ℝ) : ℂ)) *
            f (uCirc θ)) := rfl
    rw [hsmul_eq, eLpNorm_const_smul, enorm_ofReal_nonneg hM_nn, hM_eq]
    -- Transport L^p norm from EuclideanSpace ℝ (Fin 2) to ℂ via e2ToC.measurePreserving
    have hmp : MeasurePreserving e2ToC volume volume :=
      e2ToC.measurePreserving
    have hcomp : eLpNorm (fun x : EuclideanSpace ℝ (Fin 2) =>
        ∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ (e2ToC x) (uCirc θ) : ℝ) : ℂ)) *
            f (uCirc θ))
        (ENNReal.ofReal p) volume =
      eLpNorm (fun z : ℂ =>
        ∫ θ in Ioo (-π) π,
          Complex.exp (Complex.I * ((inner ℝ z (uCirc θ) : ℝ) : ℂ)) *
            f (uCirc θ))
        (ENNReal.ofReal p) volume := by
      have hemb : MeasurableEmbedding e2ToC :=
        e2ToC.toHomeomorph.measurableEmbedding
      rw [← hmp.map_eq, hemb.eLpNorm_map_measure]
      rfl
    rw [hcomp, mul_comm]
    gcongr
    exact hcore f hf_meas hf_bd
