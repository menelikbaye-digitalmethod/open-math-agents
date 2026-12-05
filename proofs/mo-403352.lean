import OMAStatements.S_mo_403352
import Mathlib

namespace OMA.P_mo_403352

open OMA.S_mo_403352
open MeasureTheory Filter Topology

/-! ### 1. Gaussian density integrability and moments -/

lemma gaussianDensity_pos (x : ℝ) : 0 < gaussianDensity x := by
  unfold gaussianDensity
  positivity

lemma gaussianDensity_nonneg (x : ℝ) : 0 ≤ gaussianDensity x :=
  le_of_lt (gaussianDensity_pos x)

lemma measurable_gaussianDensity : Measurable gaussianDensity := by
  unfold gaussianDensity; fun_prop

lemma measurable_weight (d : ℕ) (c : ℝ) : Measurable (weight d c) := by
  unfold weight
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (by fun_prop) measurable_const

lemma gaussianDensity_mul (x y : ℝ) :
    gaussianDensity x * gaussianDensity y =
      (1 / (2 * Real.pi)) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
  unfold gaussianDensity
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt hpi]
  have hexp : -x ^ 2 / 2 + -y ^ 2 / 2 = -(x ^ 2 + y ^ 2) / 2 := by ring
  rw [hexp]; ring

lemma integrable_gaussianDensity : Integrable gaussianDensity := by
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h1 : gaussianDensity = fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    unfold gaussianDensity
    rw [div_eq_inv_mul]
    congr 2; ring
  rw [h1]
  exact h.const_mul _

lemma integral_gaussianDensity : ∫ x : ℝ, gaussianDensity x = 1 := by
  have h1 : gaussianDensity = fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    unfold gaussianDensity
    rw [div_eq_inv_mul]
    congr 2; ring
  rw [h1, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

lemma integrable_sq_mul_gaussianDensity :
    Integrable (fun x : ℝ => x ^ 2 * gaussianDensity x) := by
  have hdom : Integrable (fun x : ℝ =>
      (4 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' ((measurable_id.pow_const 2).mul measurable_gaussianDensity).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (gaussianDensity_nonneg x))]
  unfold gaussianDensity
  have h1 : x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by
    have := Real.add_one_le_exp (x ^ 2 / 4)
    linarith
  have hexp : Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hmul : x ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← hexp]
    have hpos : 0 ≤ Real.exp (-x ^ 2 / 2) := Real.exp_nonneg _
    nlinarith
  calc x ^ 2 * (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = (x ^ 2 * Real.exp (-x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by ring
    _ ≤ (4 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) / Real.sqrt (2 * Real.pi) :=
        div_le_div_of_nonneg_right hmul (le_of_lt hpi)
    _ = 4 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring

lemma integrable_abs_h_mul_g {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => |h x| * gaussianDensity x) := by
  have hdom : Integrable (fun x => gaussianDensity x + h x ^ 2 * gaussianDensity x) :=
    integrable_gaussianDensity.add hh2
  refine hdom.mono' ((hm.norm).mul measurable_gaussianDensity).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianDensity_nonneg x))]
  have hab : |h x| ≤ 1 + h x ^ 2 := by
    nlinarith [sq_nonneg (|h x| - 1), sq_abs (h x)]
  nlinarith [gaussianDensity_nonneg x]

lemma integrable_h_mul_g {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => h x * gaussianDensity x) := by
  refine (integrable_abs_h_mul_g hm hh2).mono'
    (hm.mul measurable_gaussianDensity).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensity_nonneg x)]

lemma integrable_abs_xh_mul_g {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => |x * h x| * gaussianDensity x) := by
  have hdom : Integrable (fun x => x ^ 2 * gaussianDensity x + h x ^ 2 * gaussianDensity x) :=
    integrable_sq_mul_gaussianDensity.add hh2
  refine hdom.mono' (((measurable_id.mul hm).norm).mul measurable_gaussianDensity).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianDensity_nonneg x))]
  have hab : |x * h x| ≤ x ^ 2 + h x ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x| - |h x|), sq_abs x, sq_abs (h x)]
  nlinarith [gaussianDensity_nonneg x]

lemma integrable_xh_mul_g {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => x * h x * gaussianDensity x) := by
  refine (integrable_abs_xh_mul_g hm hh2).mono'
    ((measurable_id.mul hm).mul measurable_gaussianDensity).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensity_nonneg x)]

/-! ### 2. Uniform exponential bound and limit of `weight d c u` -/

lemma weight_nonneg (d : ℕ) (c u : ℝ) : 0 ≤ weight d c u := by
  unfold weight
  split_ifs with h
  · by_cases hd : d = 0
    · subst hd
      simp only [Nat.cast_zero, div_zero, sub_zero, Real.one_rpow]
      norm_num
    · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hpos : 0 ≤ 1 - u / (d : ℝ) := by
        rw [sub_nonneg, div_le_one hdpos]
        exact le_of_lt h
      exact Real.rpow_nonneg hpos _
  · exact le_rfl

lemma weight_le_exp {d : ℕ} {c u : ℝ} (hc : 0 ≤ c) (hd : c + 2 ≤ (d : ℝ)) (_hu : 0 ≤ u) :
    weight d c u ≤ Real.exp (c / 2) * Real.exp (-u / 2) := by
  unfold weight
  split_ifs with h
  · have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have h1 : 0 < 1 - u / (d : ℝ) := by
      rw [sub_pos, div_lt_one hdpos]; exact h
    rw [Real.rpow_def_of_pos h1, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (1 - u / (d : ℝ)) ≤ -u / (d : ℝ) := by
      have h0 := Real.log_le_sub_one_of_pos h1
      have heq : 1 - u / (d : ℝ) - 1 = -u / (d : ℝ) := by ring
      linarith
    have hcoeff : 0 ≤ ((d : ℝ) - c) / 2 := by linarith
    have hmul : ((d : ℝ) - c) / 2 * Real.log (1 - u / (d : ℝ)) ≤
        ((d : ℝ) - c) / 2 * (-u / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hcoeff
    have hsimp : ((d : ℝ) - c) / 2 * (-u / (d : ℝ)) = -u / 2 + (c / 2) * (u / (d : ℝ)) := by
      field_simp [ne_of_gt hdpos]; ring
    have hud : u / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr (le_of_lt h)
    have hct : (c / 2) * (u / (d : ℝ)) ≤ c / 2 := by nlinarith
    linarith
  · positivity

lemma tendsto_weight (c u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun d : ℕ => weight d c u) atTop (𝓝 (Real.exp (-u / 2))) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hev : ∀ᶠ d : ℕ in atTop, weight d c 0 = Real.exp (-0 / 2) := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      simp [weight, hdpos]
    exact tendsto_const_nhds.congr' (hev.mono fun d h => h.symm)
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hderiv : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
      have hlog : HasDerivAt Real.log (1 - (0 : ℝ))⁻¹ (1 - (0 : ℝ)) :=
        Real.hasDerivAt_log (by norm_num)
      exact (hlog.comp (0 : ℝ) hsub).congr_deriv (by norm_num)
    have hslope : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      simpa [div_eq_inv_mul, smul_eq_mul] using hs
    have hu_div : Tendsto (fun d : ℕ => u / (d : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := u)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_ge_atTop 1] with d hd
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (div_pos hupos hdpos))
    have hlog_lim : Tendsto (fun d : ℕ => Real.log (1 - u / (d : ℝ)) / (u / (d : ℝ))) atTop (𝓝 (-1)) :=
      hslope.comp hu_div
    have hc_div : Tendsto (fun d : ℕ => 1 - c / (d : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun d : ℕ => c / (d : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hexp_arg : Tendsto (fun d : ℕ => ((d : ℝ) - c) / 2 * Real.log (1 - u / (d : ℝ)))
        atTop (𝓝 (-u / 2)) := by
      have hprod : Tendsto (fun d : ℕ =>
          (1 - c / (d : ℝ)) * (u / 2) * (Real.log (1 - u / (d : ℝ)) / (u / (d : ℝ))))
          atTop (𝓝 (1 * (u / 2) * (-1))) :=
        (hc_div.mul tendsto_const_nhds).mul hlog_lim
      have htarget : (1 : ℝ) * (u / 2) * (-1) = -u / 2 := by ring
      rw [htarget] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hune : u ≠ 0 := ne_of_gt hupos
      field_simp [hdne, hune]
    have hreal := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
    refine hreal.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt u
    filter_upwards [eventually_ge_atTop (max N 1)] with d hd
    have hdu : u < (d : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hd)
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := le_trans (le_max_right N 1) hd
      exact_mod_cast this
    have h1 : 0 < 1 - u / (d : ℝ) := by rw [sub_pos, div_lt_one hdpos]; exact hdu
    dsimp only [Function.comp_apply]
    unfold weight
    rw [if_pos hdu, Real.rpow_def_of_pos h1]
    congr 1; ring

lemma kernel_zero_eq (d : ℕ) (hd : 8 ≤ d) (x y : ℝ) :
    kernel d 0 x y = ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (x ^ 2 + y ^ 2) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hexp_pos : (0 : ℝ) < ((d : ℝ) - 4) / 2 := by
    have : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold kernel weight
  simp only [sq, mul_zero, sub_zero, Real.sqrt_one, mul_one, zero_mul]
  congr 1
  by_cases h : x * x + y * y < (d : ℝ)
  · rw [if_pos h]
    have h1 : 0 ≤ 1 - (x * x + y * y) / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hdpos]; linarith
    rw [max_eq_right h1]
  · rw [if_neg h]
    have h1 : 1 - (x * x + y * y) / (d : ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hdpos]; linarith
    rw [max_eq_left h1, Real.zero_rpow (ne_of_gt hexp_pos)]

/-! ### 3. Clause 1: Differentiating under the integral sign at `q = 0` -/

lemma hasDerivAt_posPow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ α) (if 0 < t then α * t ^ (α - 1) else 0) t := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    have h1 : HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t := by
      simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt ht)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [max_eq_right (le_of_lt hs)]
  · by_cases hlt : t < 0
    · rw [if_neg ht]
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt] with s hs
      rw [max_eq_left (le_of_lt hs), Real.zero_rpow (by linarith)]
    · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) (not_lt.mp hlt)
      subst ht0
      rw [if_neg (lt_irrefl 0), hasDerivAt_iff_isLittleO]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hα1 : 0 < α - 1 := by linarith
      have htend : Tendsto (fun s : ℝ => |s| ^ (α - 1)) (𝓝 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ => r ^ (α - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (α - 1))) :=
          (Real.continuous_rpow_const (le_of_lt hα1)).continuousAt.tendsto
        rw [Real.zero_rpow (ne_of_gt hα1)] at h0
        exact h0.comp (continuous_abs.tendsto' 0 0 abs_zero)
      filter_upwards [htend.eventually (gt_mem_nhds hc)] with s hs
      rw [max_self, Real.zero_rpow (by linarith), sub_zero, smul_zero, sub_zero,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_left 0 s) α)]
      by_cases hs0 : s ≤ 0
      · rw [max_eq_left hs0, Real.zero_rpow (by linarith)]; positivity
      · have hspos : 0 < s := not_le.mp hs0
        rw [max_eq_right (le_of_lt hspos)]
        have habs : |s| = s := abs_of_pos hspos
        rw [sub_zero, habs]
        rw [habs] at hs
        have hpow : s ^ α = s ^ (α - 1) * s := by
          rw [← Real.rpow_add_one (ne_of_gt hspos)]; ring_nf
        rw [hpow]
        nlinarith

noncomputable def kA (d : ℕ) (q : ℝ) : ℝ :=
  ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ) * Real.sqrt (1 - q ^ 2))

noncomputable def kA' (d : ℕ) (q : ℝ) : ℝ :=
  ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (q / (Real.sqrt (1 - q ^ 2) * (1 - q ^ 2)))

noncomputable def kB (d : ℕ) (q x y : ℝ) : ℝ :=
  1 - (x ^ 2 - 2 * q * x * y + y ^ 2) / ((d : ℝ) * (1 - q ^ 2))

noncomputable def kB' (d : ℕ) (q x y : ℝ) : ℝ :=
  (2 * x * y * (1 - q ^ 2) - 2 * q * (x ^ 2 - 2 * q * x * y + y ^ 2)) /
    ((d : ℝ) * (1 - q ^ 2) ^ 2)

noncomputable def kernelDeriv (d : ℕ) (q x y : ℝ) : ℝ :=
  kA' d q * (max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2) +
    kA d q * ((if 0 < kB d q x y then
      (((d : ℝ) - 4) / 2) * (kB d q x y) ^ (((d : ℝ) - 6) / 2) else 0) * kB' d q x y)

lemma hasDerivAt_kA {d : ℕ} {q : ℝ} (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) :
    HasDerivAt (kA d) (kA' d q) q := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * q) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_pow 2 q)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
      ((-2 * q) / (2 * Real.sqrt (1 - q ^ 2))) q :=
    hsq.sqrt (ne_of_gt h1q)
  have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹)
      (-((-2 * q) / (2 * Real.sqrt (1 - q ^ 2))) / (Real.sqrt (1 - q ^ 2)) ^ 2) q :=
    hsqrt.inv (ne_of_gt (Real.sqrt_pos.mpr h1q))
  have hconst := hinv.const_mul (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)))
  have heq : (fun s => ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (Real.sqrt (1 - s ^ 2))⁻¹) = kA d := by
    funext s; unfold kA; ring
  rw [heq] at hconst
  refine hconst.congr_deriv ?_
  unfold kA'
  rw [Real.sq_sqrt (le_of_lt h1q)]
  have hsr : Real.sqrt (1 - q ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1q)
  field_simp [hsr, ne_of_gt h1q]

lemma hasDerivAt_kB {d : ℕ} (hd : 8 ≤ d) {q : ℝ} (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) (x y : ℝ) :
    HasDerivAt (fun s => kB d s x y) (kB' d q x y) q := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnum : HasDerivAt (fun s : ℝ => x ^ 2 - 2 * s * x * y + y ^ 2) (-2 * x * y) q := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s * x * y) (2 * x * y) q := by
      have h0 : HasDerivAt (fun s : ℝ => (2 * x * y) * s) ((2 * x * y) * 1) q :=
        (hasDerivAt_id q).const_mul (2 * x * y)
      have hf : (fun s : ℝ => (2 * x * y) * s) = (fun s : ℝ => 2 * s * x * y) := by
        funext s; ring
      rw [hf] at h0
      exact h0.congr_deriv (by ring)
    exact (((hasDerivAt_const q (x ^ 2)).sub h1).add (hasDerivAt_const q (y ^ 2))).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun s : ℝ => (d : ℝ) * (1 - s ^ 2)) ((d : ℝ) * (-2 * q)) q := by
    have hsq : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * q) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_pow 2 q)).congr_deriv (by ring)
    exact hsq.const_mul (d : ℝ)
  have hq' := (hasDerivAt_const q (1 : ℝ)).sub
    (hnum.div hden (ne_of_gt (mul_pos hdpos h1q)))
  refine hq'.congr_deriv ?_
  unfold kB'
  field_simp [ne_of_gt hdpos, ne_of_gt h1q]
  ring

lemma hasDerivAt_kernel {d : ℕ} (hd : 8 ≤ d) {q : ℝ}
    (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) (x y : ℝ) :
    HasDerivAt (fun s => kernel d s x y) (kernelDeriv d q x y) q := by
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα : 1 < ((d : ℝ) - 4) / 2 := by linarith
  have hA := hasDerivAt_kA (d := d) hq
  have hB := hasDerivAt_kB hd hq x y
  have hpow := (hasDerivAt_posPow hα (kB d q x y)).comp q hB
  have hmul := hA.mul hpow
  have hfun : (kA d * ((fun s : ℝ => (max 0 s) ^ (((d : ℝ) - 4) / 2)) ∘ fun s => kB d s x y)) =
      (fun s => kernel d s x y) := by
    funext s; rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  unfold kernelDeriv
  have hsub : ((d : ℝ) - 4) / 2 - 1 = ((d : ℝ) - 6) / 2 := by ring
  rw [hsub]; rfl

lemma kernelDeriv_zero {d : ℕ} (hd : 8 ≤ d) (x y : ℝ) :
    kernelDeriv d 0 x y =
      ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) * x * y *
        weight d 6 (x ^ 2 + y ^ 2) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold kernelDeriv kA' kA kB kB' weight
  simp only [sq, mul_zero, zero_mul, sub_zero, zero_div, zero_add, Real.sqrt_one, mul_one]
  by_cases h : x * x + y * y < (d : ℝ)
  · have hpos : 0 < 1 - (x * x + y * y) / (d : ℝ) := by
      rw [sub_pos, div_lt_one hdpos]; exact h
    rw [if_pos hpos, if_pos h]
    field_simp [ne_of_gt hdpos]
  · have hnpos : ¬ 0 < 1 - (x * x + y * y) / (d : ℝ) := by
      rw [not_lt, sub_nonpos, one_le_div hdpos]; exact not_lt.mp h
    rw [if_neg hnpos, if_neg h]
    ring

lemma kB_le_zero_of_large {d : ℕ} (hd : 8 ≤ d) {q : ℝ}
    (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) {x y : ℝ} (hlarge : 2 * (d : ℝ) ≤ x ^ 2 + y ^ 2) :
    kB d q x y ≤ 0 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  have hqabs : |q| < 1 / 4 := hq
  have h1q : 0 < 1 - q ^ 2 := by nlinarith [abs_lt.mp hqabs]
  have h1q_le : 1 - q ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hquad : (3 / 4 : ℝ) * (x ^ 2 + y ^ 2) ≤ x ^ 2 - 2 * q * x * y + y ^ 2 := by
    have h2xy : 2 * q * x * y ≤ (1 / 4 : ℝ) * (x ^ 2 + y ^ 2) := by
      have hab : |2 * q * x * y| ≤ (1 / 4 : ℝ) * (x ^ 2 + y ^ 2) := by
        have h1 : |2 * q * x * y| = 2 * |q| * (|x| * |y|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
        rw [h1]
        have h2 : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
          nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
        nlinarith [abs_nonneg q]
      exact (le_abs_self _).trans hab
    linarith
  unfold kB
  rw [sub_nonpos, one_le_div (mul_pos hdpos h1q)]
  nlinarith

lemma kernel_le_bound {d : ℕ} (hd : 8 ≤ d) {q : ℝ}
    (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) (x y : ℝ) :
    |kernel d q x y| ≤
      (4 * Real.exp (d : ℝ)) * gaussianDensity x * gaussianDensity y := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
  have hexp_pos : (0 : ℝ) < ((d : ℝ) - 4) / 2 := by linarith
  by_cases hlarge : 2 * (d : ℝ) ≤ x ^ 2 + y ^ 2
  · have hB0 := kB_le_zero_of_large hd hq hlarge
    have hk0 : kernel d q x y = 0 := by
      change kA d q * (max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2) = 0
      rw [max_eq_left hB0, Real.zero_rpow (ne_of_gt hexp_pos), mul_zero]
    rw [hk0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (gaussianDensity_nonneg x)) (gaussianDensity_nonneg y)
  · have hlt : x ^ 2 + y ^ 2 < 2 * (d : ℝ) := not_le.mp hlarge
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
    have h1q_ge : (15 / 16 : ℝ) ≤ 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - q ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hA_nonneg : 0 ≤ kA d q := by
      unfold kA; positivity
    have hA_le : kA d q ≤ 2 / (2 * Real.pi) := by
      unfold kA
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 * Real.pi * (d : ℝ)) * (1 / 2) ≤ (2 * Real.pi * (d : ℝ)) * Real.sqrt (1 - q ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      have h3 : ((d : ℝ) - 2) * (2 * Real.pi) ≤ (d : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith
    have hB_le : kB d q x y ≤ 1 := by
      unfold kB
      have hquad_nn : 0 ≤ x ^ 2 - 2 * q * x * y + y ^ 2 := by
        have : |q| ≤ 1 := by linarith
        nlinarith [sq_nonneg (x - q * y), sq_nonneg y, sq_abs q]
      have hdiv_nn : 0 ≤ (x ^ 2 - 2 * q * x * y + y ^ 2) / ((d : ℝ) * (1 - q ^ 2)) := by
        positivity
      linarith
    have hpow_le : (max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_left 0 _) (max_le (by norm_num) hB_le) (le_of_lt hexp_pos)
    have hker_nn : 0 ≤ kernel d q x y :=
      mul_nonneg hA_nonneg (Real.rpow_nonneg (le_max_left 0 _) _)
    have hker_le : |kernel d q x y| ≤ 2 / (2 * Real.pi) := by
      rw [abs_of_nonneg hker_nn]
      change kA d q * (max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2) ≤ 2 / (2 * Real.pi)
      nlinarith
    have hexp_ge : 1 ≤ Real.exp (d : ℝ) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    rw [mul_assoc, gaussianDensity_mul]
    calc |kernel d q x y|
        ≤ 2 / (2 * Real.pi) := hker_le
      _ ≤ 4 * (1 / (2 * Real.pi)) * (Real.exp (d : ℝ) * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
          have hpi : 0 < 1 / (2 * Real.pi) := by positivity
          have h2 : 2 / (2 * Real.pi) = 2 * (1 / (2 * Real.pi)) := by ring
          rw [h2]; nlinarith
      _ = 4 * Real.exp (d : ℝ) * (1 / (2 * Real.pi) * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by ring

set_option maxHeartbeats 400000 in
lemma kernelDeriv_le_bound {d : ℕ} (hd : 8 ≤ d) {q : ℝ}
    (hq : q ∈ Metric.ball (0 : ℝ) (1 / 4)) (x y : ℝ) :
    |kernelDeriv d q x y| ≤
      (64 * (d : ℝ) * Real.exp (d : ℝ)) * gaussianDensity x * gaussianDensity y := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
  have hexp4 : (0 : ℝ) < ((d : ℝ) - 4) / 2 := by linarith
  have hexp6 : (0 : ℝ) < ((d : ℝ) - 6) / 2 := by linarith
  by_cases hlarge : 2 * (d : ℝ) ≤ x ^ 2 + y ^ 2
  · have hB0 := kB_le_zero_of_large hd hq hlarge
    have hkd0 : kernelDeriv d q x y = 0 := by
      unfold kernelDeriv
      rw [max_eq_left hB0, Real.zero_rpow (ne_of_gt hexp4), if_neg (not_lt.mpr hB0)]
      ring
    rw [hkd0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (gaussianDensity_nonneg x)) (gaussianDensity_nonneg y)
  · have hlt : x ^ 2 + y ^ 2 < 2 * (d : ℝ) := not_le.mp hlarge
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
    have h1q_ge : (15 / 16 : ℝ) ≤ 1 - q ^ 2 := by nlinarith [abs_lt.mp hq]
    have h1q_le : 1 - q ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - q ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hB_le : kB d q x y ≤ 1 := by
      unfold kB
      have hquad_nn : 0 ≤ x ^ 2 - 2 * q * x * y + y ^ 2 := by
        have : |q| ≤ 1 := by linarith
        nlinarith [sq_nonneg (x - q * y), sq_nonneg y, sq_abs q]
      have hdiv_nn : 0 ≤ (x ^ 2 - 2 * q * x * y + y ^ 2) / ((d : ℝ) * (1 - q ^ 2)) := by
        positivity
      linarith
    have hA_le : |kA d q| ≤ 2 / (2 * Real.pi) := by
      rw [abs_of_nonneg (by unfold kA; positivity)]
      unfold kA
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 * Real.pi * (d : ℝ)) * (1 / 2) ≤ (2 * Real.pi * (d : ℝ)) * Real.sqrt (1 - q ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      have h3 : ((d : ℝ) - 2) * (2 * Real.pi) ≤ (d : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith
    have hA'_le : |kA' d q| ≤ 2 / (2 * Real.pi) := by
      unfold kA'
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ))),
        abs_div, abs_of_pos (by positivity : 0 < Real.sqrt (1 - q ^ 2) * (1 - q ^ 2))]
      have hfrac1 : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) ≤ 1 / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hfrac2 : |q| / (Real.sqrt (1 - q ^ 2) * (1 - q ^ 2)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [abs_lt.mp hq]
      have h2 : 2 / (2 * Real.pi) = (1 / (2 * Real.pi)) * 2 := by ring
      rw [h2]
      exact mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
    have hB'_le : |kB' d q x y| ≤ 16 := by
      unfold kB'
      rw [abs_div, abs_of_pos (by positivity : 0 < (d : ℝ) * (1 - q ^ 2) ^ 2)]
      rw [div_le_iff₀ (by positivity)]
      have h2xy : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      have hqnum : |2 * x * y * (1 - q ^ 2) - 2 * q * (x ^ 2 - 2 * q * x * y + y ^ 2)| ≤
          2 * (x ^ 2 + y ^ 2) + (1 / 2) * (2 * (x ^ 2 + y ^ 2)) := by
        have htri := abs_sub (2 * x * y * (1 - q ^ 2)) (2 * q * (x ^ 2 - 2 * q * x * y + y ^ 2))
        have hterm1 : |2 * x * y * (1 - q ^ 2)| ≤ 2 * (x ^ 2 + y ^ 2) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - q ^ 2)]
          nlinarith [sq_nonneg x, sq_nonneg y]
        have hquad_le : |x ^ 2 - 2 * q * x * y + y ^ 2| ≤ 2 * (x ^ 2 + y ^ 2) := by
          have h1 : x ^ 2 - 2 * q * x * y + y ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
            have := (neg_abs_le (2 * q * x * y))
            have h2 : |2 * q * x * y| ≤ x ^ 2 + y ^ 2 := by
              rw [show 2 * q * x * y = q * (2 * x * y) by ring, abs_mul]
              nlinarith [abs_nonneg q, abs_lt.mp hq, sq_nonneg x, sq_nonneg y]
            linarith
          have h2 : 0 ≤ x ^ 2 - 2 * q * x * y + y ^ 2 := by
            nlinarith [sq_nonneg (x - q * y), sq_nonneg y, abs_lt.mp hq]
          rw [abs_of_nonneg h2]; exact h1
        have hterm2 : |2 * q * (x ^ 2 - 2 * q * x * y + y ^ 2)| ≤ (1 / 2) * (2 * (x ^ 2 + y ^ 2)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [abs_nonneg q, abs_lt.mp hq, sq_nonneg x, sq_nonneg y]
        linarith
      have hsq16 : (15 / 16 : ℝ) ^ 2 ≤ (1 - q ^ 2) ^ 2 := by nlinarith
      nlinarith
    have hpow4 : |(max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (le_max_left 0 _) _)]
      exact Real.rpow_le_one (le_max_left 0 _) (max_le (by norm_num) hB_le) (le_of_lt hexp4)
    have hpow6 : |if 0 < kB d q x y then (((d : ℝ) - 4) / 2) * (kB d q x y) ^ (((d : ℝ) - 6) / 2) else 0| ≤
        (d : ℝ) := by
      split_ifs with hb
      · rw [abs_of_nonneg (mul_nonneg (le_of_lt hexp4) (Real.rpow_nonneg (le_of_lt hb) _))]
        have h1 : (kB d q x y) ^ (((d : ℝ) - 6) / 2) ≤ 1 :=
          Real.rpow_le_one (le_of_lt hb) hB_le (le_of_lt hexp6)
        nlinarith
      · rw [abs_zero]; linarith
    have hkd_le : |kernelDeriv d q x y| ≤ 64 * (d : ℝ) * (1 / (2 * Real.pi)) := by
      have htri := abs_add_le
        (kA' d q * (max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2))
        (kA d q * ((if 0 < kB d q x y then
          (((d : ℝ) - 4) / 2) * (kB d q x y) ^ (((d : ℝ) - 6) / 2) else 0) * kB' d q x y))
      rw [abs_mul, abs_mul, abs_mul] at htri
      have h1 : |kA' d q| * |(max 0 (kB d q x y)) ^ (((d : ℝ) - 4) / 2)| ≤ 2 / (2 * Real.pi) := by
        nlinarith [abs_nonneg (kA' d q), Real.pi_pos]
      have h2 : |if 0 < kB d q x y then (((d : ℝ) - 4) / 2) * (kB d q x y) ^ (((d : ℝ) - 6) / 2) else 0| *
          |kB' d q x y| ≤ 16 * (d : ℝ) := by
        nlinarith [abs_nonneg (kB' d q x y)]
      have h3 : |kA d q| * (|if 0 < kB d q x y then (((d : ℝ) - 4) / 2) * (kB d q x y) ^ (((d : ℝ) - 6) / 2) else 0| *
          |kB' d q x y|) ≤ (2 / (2 * Real.pi)) * (16 * (d : ℝ)) := by
        exact mul_le_mul hA_le h2 (by positivity) (by positivity)
      have hpi : 0 < 1 / (2 * Real.pi) := by positivity
      calc |kernelDeriv d q x y|
          ≤ 2 / (2 * Real.pi) + 2 / (2 * Real.pi) * (16 * (d : ℝ)) := by unfold kernelDeriv; linarith
        _ = (2 + 32 * (d : ℝ)) * (1 / (2 * Real.pi)) := by ring
        _ ≤ 64 * (d : ℝ) * (1 / (2 * Real.pi)) := by nlinarith
    have hexp_ge : 1 ≤ Real.exp (d : ℝ) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [hlt])
    rw [mul_assoc, gaussianDensity_mul]
    calc |kernelDeriv d q x y|
        ≤ 64 * (d : ℝ) * (1 / (2 * Real.pi)) := hkd_le
      _ ≤ 64 * (d : ℝ) * (1 / (2 * Real.pi)) * (Real.exp (d : ℝ) * Real.exp (-(x ^ 2 + y ^ 2) / 2)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = 64 * (d : ℝ) * Real.exp (d : ℝ) * (1 / (2 * Real.pi) * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by ring

lemma clause1 {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x))
    (d : ℕ) (hd : 8 ≤ d) :
    HasDerivAt (correlation d h)
      (∫ p : ℝ × ℝ, h p.1 * h p.2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) *
        (((d : ℝ) - 4) / (d : ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2))) 0 := by
  have hcor_eq : correlation d h =ᶠ[𝓝 0] spherical d h := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with q hq
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
    have hq1 : q ≠ 1 := by linarith [(abs_lt.mp hq).2]
    have hqm1 : q ≠ -1 := by linarith [(abs_lt.mp hq).1]
    simp [correlation, hq1, hqm1]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hcor_eq)
  have hF_int : Integrable (fun p : ℝ × ℝ =>
      (64 * (d : ℝ) * Real.exp (d : ℝ)) *
        ((|h p.1| * gaussianDensity p.1) * (|h p.2| * gaussianDensity p.2))) :=
    ((integrable_abs_h_mul_g hm hh2).mul_prod (integrable_abs_h_mul_g hm hh2)).const_mul _
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (ℝ × ℝ)))
    (s := Metric.ball (0 : ℝ) (1 / 4))
    (F := fun q (p : ℝ × ℝ) => h p.1 * h p.2 * kernel d q p.1 p.2)
    (F' := fun q (p : ℝ × ℝ) => h p.1 * h p.2 * kernelDeriv d q p.1 p.2)
    (bound := fun p : ℝ × ℝ =>
      (64 * (d : ℝ) * Real.exp (d : ℝ)) *
        ((|h p.1| * gaussianDensity p.1) * (|h p.2| * gaussianDensity p.2)))
    (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 (by norm_num))
    (Filter.Eventually.of_forall fun q => by
      refine Measurable.aestronglyMeasurable ?_
      unfold kernel
      fun_prop)
    (by
      have hdom0 : Integrable (fun p : ℝ × ℝ =>
          (4 * Real.exp (d : ℝ)) *
            ((|h p.1| * gaussianDensity p.1) * (|h p.2| * gaussianDensity p.2))) :=
        ((integrable_abs_h_mul_g hm hh2).mul_prod (integrable_abs_h_mul_g hm hh2)).const_mul _
      refine hdom0.mono' (Measurable.aestronglyMeasurable (by unfold kernel; fun_prop))
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hkb := kernel_le_bound hd (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)) p.1 p.2
      calc |h p.1| * |h p.2| * |kernel d 0 p.1 p.2|
          ≤ |h p.1| * |h p.2| * ((4 * Real.exp (d : ℝ)) * gaussianDensity p.1 * gaussianDensity p.2) :=
            mul_le_mul_of_nonneg_left hkb (by positivity)
        _ = 4 * Real.exp (d : ℝ) * (|h p.1| * gaussianDensity p.1 * (|h p.2| * gaussianDensity p.2)) := by ring)
    (by
      refine Measurable.aestronglyMeasurable ?_
      have heq : (fun p : ℝ × ℝ => h p.1 * h p.2 * kernelDeriv d 0 p.1 p.2) =
          (fun p : ℝ × ℝ => h p.1 * h p.2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) *
            (((d : ℝ) - 4) / (d : ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2))) := by
        funext p; rw [kernelDeriv_zero hd p.1 p.2]
      rw [heq]
      have hw6 : Measurable (fun p : ℝ × ℝ => weight d 6 (p.1 ^ 2 + p.2 ^ 2)) :=
        (measurable_weight d 6).comp (by fun_prop)
      exact ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
        ((((measurable_const.mul measurable_fst).mul measurable_snd)).mul hw6))
    (ae_of_all _ fun p q hq => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hkb := kernelDeriv_le_bound hd hq p.1 p.2
      calc |h p.1| * |h p.2| * |kernelDeriv d q p.1 p.2|
          ≤ |h p.1| * |h p.2| * ((64 * (d : ℝ) * Real.exp (d : ℝ)) * gaussianDensity p.1 * gaussianDensity p.2) :=
            mul_le_mul_of_nonneg_left hkb (by positivity)
        _ = 64 * (d : ℝ) * Real.exp (d : ℝ) *
              (|h p.1| * gaussianDensity p.1 * (|h p.2| * gaussianDensity p.2)) := by ring)
    hF_int
    (ae_of_all _ fun p q hq =>
      (hasDerivAt_kernel hd hq p.1 p.2).const_mul (h p.1 * h p.2))
  have hres := hmain.2
  have heq : (∫ p : ℝ × ℝ, h p.1 * h p.2 * kernelDeriv d 0 p.1 p.2) =
      ∫ p : ℝ × ℝ, h p.1 * h p.2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) *
        (((d : ℝ) - 4) / (d : ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2)) := by
    congr 1; funext p; rw [kernelDeriv_zero hd p.1 p.2]
  rwa [heq] at hres

/-! ### 4. Clauses 2, 3, 4: High-dimensional Gaussian limits via DCT -/

lemma tendsto_d_sub_div (c : ℝ) :
    Tendsto (fun d : ℕ => ((d : ℝ) - c) / (d : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun d : ℕ => c / (d : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun d : ℕ => 1 - c / (d : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp [hdne]

lemma clause2 {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => correlation d h 0) atTop
      (𝓝 ((∫ x : ℝ, h x * gaussianDensity x) ^ 2)) := by
  have hlim : Tendsto (fun d : ℕ =>
      ∫ p : ℝ × ℝ, h p.1 * h p.2 *
        (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2)))
      atTop (𝓝 (∫ p : ℝ × ℝ, (h p.1 * gaussianDensity p.1) * (h p.2 * gaussianDensity p.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => Real.exp 2 * ((|h p.1| * gaussianDensity p.1) * (|h p.2| * gaussianDensity p.2)))
      ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun d =>
        (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
          (measurable_const.mul ((measurable_weight d 4).comp (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 8] with d hd
      refine ae_of_all _ fun p => ?_
      have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
      have hcoeff_nn : 0 ≤ ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) := by positivity
      have hcoeff_le : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) ≤ 1 / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hw := weight_le_exp (d := d) (c := 4) (u := p.1 ^ 2 + p.2 ^ 2)
        (by norm_num) (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hcoeff_nn,
        abs_of_nonneg (weight_nonneg d 4 _)]
      have hprod : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2) ≤
          Real.exp 2 * (gaussianDensity p.1 * gaussianDensity p.2) := by
        rw [gaussianDensity_mul]
        calc ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2)
            ≤ (1 / (2 * Real.pi)) * (Real.exp (4 / 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) :=
              mul_le_mul hcoeff_le hw (weight_nonneg d 4 _) (by positivity)
          _ = Real.exp 2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
              norm_num; ring
      calc |h p.1| * |h p.2| * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2))
          ≤ |h p.1| * |h p.2| * (Real.exp 2 * (gaussianDensity p.1 * gaussianDensity p.2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Real.exp 2 * (|h p.1| * gaussianDensity p.1 * (|h p.2| * gaussianDensity p.2)) := by ring
    · exact ((integrable_abs_h_mul_g hm hh2).mul_prod (integrable_abs_h_mul_g hm hh2)).const_mul _
    · refine ae_of_all _ fun p => ?_
      have hc : Tendsto (fun d : ℕ => ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)))
          atTop (𝓝 (1 / (2 * Real.pi))) := by
        have h1 := (tendsto_d_sub_div 2).mul (tendsto_const_nhds (x := 1 / (2 * Real.pi)))
        rw [one_mul] at h1
        exact h1.congr' (Filter.Eventually.of_forall fun d => by ring)
      have hw := tendsto_weight 4 (p.1 ^ 2 + p.2 ^ 2) (by positivity)
      have hm' := (tendsto_const_nhds (x := h p.1 * h p.2)).mul (hc.mul hw)
      have hlim_eq : h p.1 * h p.2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
          (h p.1 * gaussianDensity p.1) * (h p.2 * gaussianDensity p.2) := by
        have hg := gaussianDensity_mul p.1 p.2
        calc h p.1 * h p.2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
            = h p.1 * h p.2 * (gaussianDensity p.1 * gaussianDensity p.2) := by rw [hg]
          _ = (h p.1 * gaussianDensity p.1) * (h p.2 * gaussianDensity p.2) := by ring
      rwa [hlim_eq] at hm'
  have hprod_eq : (∫ p : ℝ × ℝ, (h p.1 * gaussianDensity p.1) * (h p.2 * gaussianDensity p.2)) =
      (∫ x : ℝ, h x * gaussianDensity x) ^ 2 := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun x => h x * gaussianDensity x)
        (g := fun y => h y * gaussianDensity y), sq]
  rw [hprod_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with d hd
  simp only [correlation, (by norm_num : (0 : ℝ) ≠ 1), (by norm_num : (0 : ℝ) ≠ -1), ↓reduceIte, spherical]
  congr 1; funext p; rw [kernel_zero_eq d hd p.1 p.2]

lemma clause3 {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => deriv (correlation d h) 0) atTop
      (𝓝 ((∫ x : ℝ, x * h x * gaussianDensity x) ^ 2)) := by
  have hlim : Tendsto (fun d : ℕ =>
      ∫ p : ℝ × ℝ, h p.1 * h p.2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) *
        (((d : ℝ) - 4) / (d : ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2)))
      atTop (𝓝 (∫ p : ℝ × ℝ, (p.1 * h p.1 * gaussianDensity p.1) *
        (p.2 * h p.2 * gaussianDensity p.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => Real.exp 3 *
        ((|p.1 * h p.1| * gaussianDensity p.1) * (|p.2 * h p.2| * gaussianDensity p.2)))
      ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun d =>
        (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
          ((((measurable_const.mul measurable_fst).mul measurable_snd)).mul
            ((measurable_weight d 6).comp (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 8] with d hd
      refine ae_of_all _ fun p => ?_
      have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
      have hd4 : 0 ≤ (d : ℝ) - 4 := by linarith
      have hcoeff1_nn : 0 ≤ ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) := by positivity
      have hcoeff1_le : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) ≤ 1 / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hcoeff2_nn : 0 ≤ ((d : ℝ) - 4) / (d : ℝ) := by positivity
      have hcoeff2_le : ((d : ℝ) - 4) / (d : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hw := weight_le_exp (d := d) (c := 6) (u := p.1 ^ 2 + p.2 ^ 2)
        (by norm_num) (by linarith) (by positivity)
      have hrearr : h p.1 * h p.2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) *
          (((d : ℝ) - 4) / (d : ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2)) =
          (p.1 * h p.1) * (p.2 * h p.2) *
            (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) *
              weight d 6 (p.1 ^ 2 + p.2 ^ 2)) := by ring
      rw [hrearr, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg hcoeff1_nn hcoeff2_nn) (weight_nonneg d 6 _))]
      have hprod : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) *
          weight d 6 (p.1 ^ 2 + p.2 ^ 2) ≤
          Real.exp 3 * (gaussianDensity p.1 * gaussianDensity p.2) := by
        rw [gaussianDensity_mul]
        have h12 : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) ≤
            1 / (2 * Real.pi) := by
          nlinarith [Real.pi_pos]
        calc ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) *
              weight d 6 (p.1 ^ 2 + p.2 ^ 2)
            ≤ (1 / (2 * Real.pi)) * (Real.exp (6 / 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) :=
              mul_le_mul h12 hw (weight_nonneg d 6 _) (by positivity)
          _ = Real.exp 3 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
              norm_num; ring
      calc |p.1 * h p.1| * |p.2 * h p.2| *
            (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * (((d : ℝ) - 4) / (d : ℝ)) *
              weight d 6 (p.1 ^ 2 + p.2 ^ 2))
          ≤ |p.1 * h p.1| * |p.2 * h p.2| * (Real.exp 3 * (gaussianDensity p.1 * gaussianDensity p.2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Real.exp 3 * (|p.1 * h p.1| * gaussianDensity p.1 *
              (|p.2 * h p.2| * gaussianDensity p.2)) := by ring
    · exact ((integrable_abs_xh_mul_g hm hh2).mul_prod (integrable_abs_xh_mul_g hm hh2)).const_mul _
    · refine ae_of_all _ fun p => ?_
      have hc1 : Tendsto (fun d : ℕ => ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)))
          atTop (𝓝 (1 / (2 * Real.pi))) := by
        have h1 := (tendsto_d_sub_div 2).mul (tendsto_const_nhds (x := 1 / (2 * Real.pi)))
        rw [one_mul] at h1
        exact h1.congr' (Filter.Eventually.of_forall fun d => by ring)
      have hc2 := tendsto_d_sub_div 4
      have hw := tendsto_weight 6 (p.1 ^ 2 + p.2 ^ 2) (by positivity)
      have hm' := (tendsto_const_nhds (x := h p.1 * h p.2)).mul
        ((((hc1.mul hc2).mul (tendsto_const_nhds (x := p.1))).mul
          (tendsto_const_nhds (x := p.2))).mul hw)
      have hlim_eq : h p.1 * h p.2 * (1 / (2 * Real.pi) * 1 * p.1 * p.2 *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
          (p.1 * h p.1 * gaussianDensity p.1) * (p.2 * h p.2 * gaussianDensity p.2) := by
        have hg := gaussianDensity_mul p.1 p.2
        calc h p.1 * h p.2 * (1 / (2 * Real.pi) * 1 * p.1 * p.2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
            = (p.1 * h p.1) * (p.2 * h p.2) * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by ring
          _ = (p.1 * h p.1) * (p.2 * h p.2) * (gaussianDensity p.1 * gaussianDensity p.2) := by rw [hg]
          _ = (p.1 * h p.1 * gaussianDensity p.1) * (p.2 * h p.2 * gaussianDensity p.2) := by ring
      rwa [hlim_eq] at hm'
  have hprod_eq : (∫ p : ℝ × ℝ, (p.1 * h p.1 * gaussianDensity p.1) *
      (p.2 * h p.2 * gaussianDensity p.2)) =
      (∫ x : ℝ, x * h x * gaussianDensity x) ^ 2 := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun x => x * h x * gaussianDensity x)
        (g := fun y => y * h y * gaussianDensity y), sq]
  rw [hprod_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with d hd
  exact (clause1 hm hh2 d hd).deriv.symm

lemma clause4 {h : ℝ → ℝ} (hm : Measurable h)
    (hh2 : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => correlation d h 1) atTop
      (𝓝 (∫ x : ℝ, h x ^ 2 * gaussianDensity x)) := by
  have hlim : Tendsto (fun d : ℕ =>
      ∫ p : ℝ × ℝ, h p.1 ^ 2 *
        (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2)))
      atTop (𝓝 (∫ p : ℝ × ℝ, (h p.1 ^ 2 * gaussianDensity p.1) * gaussianDensity p.2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => Real.exp 2 * ((h p.1 ^ 2 * gaussianDensity p.1) * gaussianDensity p.2))
      ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun d =>
        (((hm.comp measurable_fst).pow_const 2).mul
          (measurable_const.mul ((measurable_weight d 4).comp (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 8] with d hd
      refine ae_of_all _ fun p => ?_
      have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
      have hcoeff_nn : 0 ≤ ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) := by positivity
      have hcoeff_le : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) ≤ 1 / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hw := weight_le_exp (d := d) (c := 4) (u := p.1 ^ 2 + p.2 ^ 2)
        (by norm_num) (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg hcoeff_nn (weight_nonneg d 4 _)))]
      have hprod : ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2) ≤
          Real.exp 2 * (gaussianDensity p.1 * gaussianDensity p.2) := by
        rw [gaussianDensity_mul]
        calc ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2)
            ≤ (1 / (2 * Real.pi)) * (Real.exp (4 / 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) :=
              mul_le_mul hcoeff_le hw (weight_nonneg d 4 _) (by positivity)
          _ = Real.exp 2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
              norm_num; ring
      calc h p.1 ^ 2 * (((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)) * weight d 4 (p.1 ^ 2 + p.2 ^ 2))
          ≤ h p.1 ^ 2 * (Real.exp 2 * (gaussianDensity p.1 * gaussianDensity p.2)) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
        _ = Real.exp 2 * (h p.1 ^ 2 * gaussianDensity p.1 * gaussianDensity p.2) := by ring
    · exact (hh2.mul_prod integrable_gaussianDensity).const_mul _
    · refine ae_of_all _ fun p => ?_
      have hc : Tendsto (fun d : ℕ => ((d : ℝ) - 2) / (2 * Real.pi * (d : ℝ)))
          atTop (𝓝 (1 / (2 * Real.pi))) := by
        have h1 := (tendsto_d_sub_div 2).mul (tendsto_const_nhds (x := 1 / (2 * Real.pi)))
        rw [one_mul] at h1
        exact h1.congr' (Filter.Eventually.of_forall fun d => by ring)
      have hw := tendsto_weight 4 (p.1 ^ 2 + p.2 ^ 2) (by positivity)
      have hm' := (tendsto_const_nhds (x := h p.1 ^ 2)).mul (hc.mul hw)
      have hlim_eq : h p.1 ^ 2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
          (h p.1 ^ 2 * gaussianDensity p.1) * gaussianDensity p.2 := by
        have hg := gaussianDensity_mul p.1 p.2
        calc h p.1 ^ 2 * (1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
            = h p.1 ^ 2 * (gaussianDensity p.1 * gaussianDensity p.2) := by rw [hg]
          _ = (h p.1 ^ 2 * gaussianDensity p.1) * gaussianDensity p.2 := by ring
      rwa [hlim_eq] at hm'
  have hprod_eq : (∫ p : ℝ × ℝ, (h p.1 ^ 2 * gaussianDensity p.1) * gaussianDensity p.2) =
      ∫ x : ℝ, h x ^ 2 * gaussianDensity x := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun x => h x ^ 2 * gaussianDensity x)
        (g := gaussianDensity), integral_gaussianDensity, mul_one]
  rw [hprod_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with d hd
  simp only [correlation, ↓reduceIte, sphericalDiagonal]
  congr 1; funext p; rw [kernel_zero_eq d hd p.1 p.2]

end OMA.P_mo_403352

theorem OMA.solution : type_of% @OMA.S_mo_403352.main :=
  fun _ hm hh2 =>
    ⟨OMA.P_mo_403352.clause1 hm hh2,
     OMA.P_mo_403352.clause2 hm hh2,
     OMA.P_mo_403352.clause3 hm hh2,
     OMA.P_mo_403352.clause4 hm hh2⟩
