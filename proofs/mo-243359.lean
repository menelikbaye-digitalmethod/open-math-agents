import OMAStatements.S_mo_243359
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace OMA.S_mo_243359

private def twoPoints : Set ℝ := {0, 1}

private theorem smooth_twoPoints : SmoothHypersurface twoPoints := by
  intro x hx
  have hball : x ∈ Metric.ball x (1 / 2 : ℝ) := Metric.mem_ball_self (by norm_num)
  refine ⟨Metric.ball x (1 / 2 : ℝ), fun y => y - x, Metric.isOpen_ball, hball,
    (contDiff_id.sub contDiff_const).contDiffOn, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, fun h => (sub_eq_zero.mp h).symm ▸ hx⟩
    intro hz
    have hy' : |y - x| < 1 / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    simp only [twoPoints, mem_insert_iff, mem_singleton_iff] at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num at *
  · rw [fderivWithin_sub_const, fderivWithin_of_isOpen Metric.isOpen_ball hball,
      show fderiv ℝ (fun y : ℝ => y) x = _ from fderiv_id]
    intro h
    have := DFunLike.congr_fun h (1 : ℝ)
    simp at this

private theorem neighborhood_twoPoints (r : ℝ) :
    neighborhood twoPoints r = Metric.ball (0 : ℝ) r ∪ Metric.ball 1 r := by
  simp [neighborhood, twoPoints]

private theorem scale_one (C R : ℝ) : scale C 1 R 1 = ENNReal.ofReal C := by
  simp [scale]

private theorem local_twoPoints : LocalEstimate twoPoints ⊤ 1 1 := by
  refine ⟨8, by norm_num, ?_⟩
  intro R hR x f _ hsupport
  let B := Metric.ball x R
  let N := neighborhood twoPoints R⁻¹
  let m := eLpNorm f ⊤ (volume.restrict B)
  have hN : volume N ≤ ENNReal.ofReal (4 * R⁻¹) := by
    change volume (neighborhood twoPoints R⁻¹) ≤ _
    rw [neighborhood_twoPoints]
    refine (measure_union_le _ _).trans ?_
    have hsum : (2 * R⁻¹) + (2 * R⁻¹) = 4 * R⁻¹ := by ring
    rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hsum]
  have hB : eLpNorm f 1 volume ≤ m * volume B := by
    rw [← eLpNorm_restrict_eq_of_support_subset (subset_trans subset_closure hsupport),
      eLpNorm_one_eq_lintegral_enorm]
    calc
      (∫⁻ y, ‖f y‖ₑ ∂volume.restrict B) ≤ ∫⁻ _, m ∂volume.restrict B :=
        lintegral_mono_ae (by simpa only [m, eLpNorm_exponent_top] using
          enorm_ae_le_eLpNormEssSup f (volume.restrict B))
      _ = m * volume B := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hFourier (w : ℝ) : ‖(𝓕 f) w‖ₑ ≤ m * volume B := by
    refine le_trans ?_ hB
    rw [Real.fourier_eq, eLpNorm_one_eq_lintegral_enorm]
    simpa only [← ofReal_norm, Circle.norm_smul] using
      (enorm_integral_le_lintegral_enorm (fun v : ℝ => Real.fourierChar (-inner ℝ v w) • f v))
  change eLpNorm (𝓕 f) 1 (volume.restrict N) ≤ scale 8 1 R 1 * m
  rw [scale_one, eLpNorm_one_eq_lintegral_enorm]
  calc
    (∫⁻ w, ‖(𝓕 f) w‖ₑ ∂volume.restrict N) ≤ ∫⁻ _, m * volume B ∂volume.restrict N :=
      lintegral_mono hFourier
    _ = m * volume B * volume N := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ m * volume B * ENNReal.ofReal (4 * R⁻¹) := mul_le_mul_right hN _
    _ = ENNReal.ofReal 8 * m := by
      rw [mul_comm m, mul_right_comm, show volume B = ENNReal.ofReal (2 * R) from
        Real.volume_ball x R, ← ENNReal.ofReal_mul (by positivity)]
      have hv : (2 * R) * (4 * R⁻¹) = 8 := by
        calc
          (2 * R) * (4 * R⁻¹) = 8 * (R * R⁻¹) := by ring
          _ = 8 := by rw [mul_inv_cancel₀ hR.ne', mul_one]
      rw [hv]

private theorem no_global_twoPoints : ¬ GlobalEstimate twoPoints ⊤ 1 1 := by
  rintro ⟨C, hC, hglobal⟩
  let a : ℝ := Real.exp (-Real.pi)
  have ha : 0 < a := Real.exp_pos _
  let t : ℝ := (C / a) ^ 2 + 1
  let z : ℂ := 1 + (t : ℂ) * Complex.I
  let b : ℂ := z⁻¹
  let f : ℝ → ℂ := fun x => Complex.exp (-Real.pi * b * (x : ℂ) ^ 2)
  have hzre : z.re = 1 := by simp [z, Complex.mul_re]
  have hzim : z.im = t := by simp [z, Complex.mul_im]
  have hzne : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    norm_num at hzre
  have hb : 0 < b.re := by
    rw [show b = z⁻¹ from rfl, Complex.inv_re, hzre]
    exact div_pos one_pos (Complex.normSq_pos.mpr hzne)
  have hf : Integrable f volume := by
    have hp : 0 < ((Real.pi : ℂ) * b).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_pos Real.pi_pos hb
    simpa [f, neg_mul] using (integrable_cexp_quadratic hp 0 0)
  have hfbound (x : ℝ) : ‖f x‖ ≤ 1 := by
    rw [show f x = Complex.exp ((-Real.pi * b) * ((x ^ 2 : ℝ) : ℂ)) by
      push_cast; rfl, Complex.norm_exp, Complex.re_mul_ofReal, neg_mul, Complex.neg_re,
      Complex.re_ofReal_mul, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hb.le) (sq_nonneg x)]
  have hfp : MemLp f ⊤ volume :=
    memLp_top_of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hfbound)
  have hsup : eLpNorm f ⊤ volume ≤ 1 := by
    simpa [eLpNorm_exponent_top] using
      (eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure ℝ))
        (Filter.Eventually.of_forall hfbound))
  let k : ℝ := Real.sqrt ‖z‖ * a
  have hCk : C < k := by
    have ht : (C / a) ^ 2 < t := by dsimp [t]; linarith
    have htz : t ≤ ‖z‖ := hzim ▸ Complex.im_le_norm z
    have hs := Real.sqrt_lt_sqrt (sq_nonneg (C / a)) (ht.trans_le htz)
    rw [Real.sqrt_sq (div_nonneg hC.le ha.le)] at hs
    exact (div_lt_iff₀ ha).mp hs
  have hfourier (x : ℝ) : ‖(𝓕 f) x‖ = Real.sqrt ‖z‖ * Real.exp (-Real.pi * x ^ 2) := by
    have hinv : (1 / b ^ (1 / 2 : ℂ)) = z ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, one_div, show b = z⁻¹ from rfl,
        Complex.inv_cpow, inv_inv]
      exact fun h => by rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
    have hexp : (-Real.pi : ℂ) / b = -Real.pi * z := by simp [b, div_eq_mul_inv]
    rw [show 𝓕 f = _ from fourier_gaussian_pi hb, norm_mul, hinv, hexp,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, Complex.norm_exp]
    congr 2
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, neg_mul, Complex.neg_re,
      Complex.re_ofReal_mul, hzre, mul_one]
  have hlower {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) 1) :
      ENNReal.ofReal k ≤ ‖(𝓕 f) x‖ₑ := by
    have hx' : |x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    rw [← ofReal_norm, hfourier]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have hs : x ^ 2 ≤ 1 := by
      rcases abs_lt.mp hx' with ⟨hlo, hhi⟩
      nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs)]
  have hsubset : Metric.ball (0 : ℝ) 1 ⊆ neighborhood twoPoints 1 := by
    rw [neighborhood_twoPoints]
    exact subset_union_left
  have hleft : ENNReal.ofReal k * 2 ≤
      eLpNorm (𝓕 f) 1 (volume.restrict (neighborhood twoPoints 1)) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hconst : ENNReal.ofReal k * 2 =
        ∫⁻ _ in Metric.ball (0 : ℝ) 1, ENNReal.ofReal k ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_ball]
      norm_num
    rw [hconst]
    refine le_trans ?_ (lintegral_mono_set hsubset)
    exact lintegral_mono_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
      (Filter.Eventually.of_forall fun _ => hlower))
  obtain ⟨T, hbound, hagree⟩ := hglobal 1 one_pos
  have hright := hbound (hfp.toLp f)
  rw [eLpNorm_congr_ae (hagree f hfp hf), eLpNorm_congr_ae (MemLp.coeFn_toLp hfp),
    inv_one, scale_one] at hright
  have habsurd : ENNReal.ofReal k ≤ ENNReal.ofReal C := calc
    ENNReal.ofReal k ≤ ENNReal.ofReal k * 2 := by
      simpa only [mul_one] using mul_le_mul_right (by norm_num : (1 : ℝ≥0∞) ≤ 2) (ENNReal.ofReal k)
    _ ≤ _ := hleft
    _ ≤ _ := hright
    _ ≤ ENNReal.ofReal C := by simpa only [mul_one] using mul_le_mul_right hsup (ENNReal.ofReal C)
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC.le).2 hCk)) habsurd

end OMA.S_mo_243359

open OMA.S_mo_243359 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243359.main) := by
  intro h
  have hc : ENNReal.HolderConjugate ⊤ 1 := inferInstance
  apply no_global_twoPoints
  exact h ℝ twoPoints smooth_twoPoints ⊤ 1 1 1 (by simp) le_rfl hc (by simp) le_rfl
    (by norm_num) local_twoPoints
