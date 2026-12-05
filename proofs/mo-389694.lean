import OMAStatements.S_mo_389694
import Mathlib

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def primitive (x : ℝ) : ℝ :=
  (x * Real.sqrt (x ^ 2 - 1) - Real.log (x + Real.sqrt (x ^ 2 - 1))) / 2

private lemma primitive_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt primitive (Real.sqrt (x ^ 2 - 1)) x := by
  let s := Real.sqrt (x ^ 2 - 1)
  have hq : 0 < x ^ 2 - 1 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsq : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hq.le
  have hp : 0 < x + s := by linarith
  have hd : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 - 1)) (x / s) x := by
    have h := (((hasDerivAt_id x).pow 2).sub_const 1).sqrt hq.ne'
    change HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 - 1))
      ((2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / (2 * s)) x at h
    have he : (2 : ℝ) * x ^ (2 - 1 : ℕ) * 1 / (2 * s) = x / s := by
      field_simp
      ring
    rwa [he] at h
  have h := (((hasDerivAt_id x).mul hd).sub (((hasDerivAt_id x).add hd).log hp.ne')).div_const 2
  change HasDerivAt primitive ((1 * s + x * (x / s) - (1 + x / s) / (x + s)) / 2) x at h
  have hlog : (1 + x / s) / (x + s) = 1 / s := by
    field_simp
    ring
  have he : (1 * s + x * (x / s) - (1 + x / s) / (x + s)) / 2 = s := by
    rw [hlog]
    field_simp
    nlinarith only [hsq]
  rwa [he] at h

private lemma cutoff_formula {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in (1 : ℝ)..R, Real.sqrt (x ^ 2 - 1)) = primitive R := by
  have hc : ContinuousOn primitive (Icc 1 R) := by
    unfold primitive
    refine ((continuous_id.mul (by fun_prop : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 - 1)))).continuousOn.sub ?_).div_const 2
    refine (by fun_prop : Continuous (fun x : ℝ => x + Real.sqrt (x ^ 2 - 1))).continuousOn.log ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    positivity
  have hi : IntervalIntegrable (fun x : ℝ => Real.sqrt (x ^ 2 - 1)) volume 1 R :=
    (by fun_prop : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 - 1))).intervalIntegrable _ _
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc
    (fun x hx => primitive_deriv hx.1) hi
  simpa [primitive] using hf

theorem OMA.solution : type_of% @OMA.S_mo_389694.main := by
  change Tendsto _ _ _
  let g : ℝ → ℝ := fun R => Real.sqrt (1 - (R ^ 2)⁻¹)
  have hg : Tendsto g atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.pow 2)
    simpa [g, inv_pow, Function.comp_def] using (Real.continuous_sqrt.tendsto (1 - (0 : ℝ) ^ 2)).comp h
  have hadd : Tendsto (fun R => 1 + g R) atTop (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add hg
  have hd := (tendsto_const_nhds (x := (-1 : ℝ))).div hadd (by norm_num)
  have hl := (Real.continuousAt_log (x := (1 : ℝ) + 1) (by norm_num)).tendsto.comp hadd
  have ht := (hd.div_const 2).sub (hl.div_const 2)
  convert ht.congr' ?_ using 1
  · norm_num
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hpos : 0 < R := by linarith
    have hn : 0 ≤ R ^ 2 - 1 := by nlinarith
    have hi : R ^ 2 - 1 = R ^ 2 * (1 - (R ^ 2)⁻¹) := by field_simp
    have hroot : Real.sqrt (R ^ 2 - 1) = R * g R := by
      dsimp [g]
      rw [hi, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hpos.le]
    have hgp : 0 < 1 + g R := by dsimp [g]; positivity
    have hh : R + Real.sqrt (R ^ 2 - 1) = R * (1 + g R) := by rw [hroot]; ring
    have hr : R * Real.sqrt (R ^ 2 - 1) - R ^ 2 = -1 / (1 + g R) := by
      apply (eq_div_iff hgp.ne').2
      have hh' : (Real.sqrt (R ^ 2 - 1) - R) * (R + Real.sqrt (R ^ 2 - 1)) = -1 := by
        nlinarith [Real.sq_sqrt hn]
      rw [hh] at hh'
      nlinarith only [hh']
    have hlog := (congrArg Real.log hh).trans (Real.log_mul hpos.ne' hgp.ne')
    rw [cutoff_formula hR]
    change -1 / (1 + g R) / 2 - Real.log (1 + g R) / 2 =
      (R * Real.sqrt (R ^ 2 - 1) - Real.log (R + Real.sqrt (R ^ 2 - 1))) / 2 -
        R ^ 2 / 2 + Real.log R / 2
    linarith only [hr, hlog]
