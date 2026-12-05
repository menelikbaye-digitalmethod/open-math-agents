import OMAStatements.S_mo_268870
import Mathlib
open OMA.S_mo_268870
private theorem lip (x y : ℝ) : |J x - J y| ≤ |x-y| := by
  have hc (z : ℝ) : IntervalIntegrable (fun t => Real.cos (z * Real.sin t)) MeasureTheory.volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  unfold J
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, ← intervalIntegral.integral_sub (hc x) (hc y)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := Real.pi) (C := |x-y|) (f := fun t => Real.cos (x*Real.sin t) - Real.cos (y*Real.sin t)) (by
    intro t ht
    rw [Real.norm_eq_abs]
    calc _ ≤ |x * Real.sin t - y * Real.sin t| := Real.abs_cos_sub_cos_le _ _
         _ = |x-y| * |Real.sin t| := by rw [← sub_mul, abs_mul]
         _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm] using h
private theorem jc : Continuous J := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  simpa [Real.dist_eq] using lip

theorem OMA.solution : type_of% @OMA.S_mo_268870.main := by
  intro a b s ha hb n hn
  let d := a/(n:ℝ)
  let p (i : ℕ) := (i:ℝ)*d
  let v (r : ℝ) := r / w b r
  have hw (r : ℝ) : 0 < r^2+b^2 := by positivity
  have cv : Continuous v := continuous_id.div (Real.continuous_sqrt.comp (by fun_prop : Continuous fun r : ℝ => r^2+b^2)) (fun r => (Real.sqrt_pos.2 (hw r)).ne')
  have cf : Continuous (fun r => J (s*r)*v r) := (jc.comp (continuous_const.mul continuous_id)).mul cv
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hi (l u : ℝ) : (∫ r in l..u, v r) = w b u - w b l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (cv.intervalIntegrable _ _)
    intro r _
    apply ((((hasDerivAt_id r).pow 2).add_const (b^2)).sqrt (hw r).ne').congr_deriv
    simp [v,w] <;> field_simp <;> ring
  have step (i : ℕ) : |(∫ r in p i..p (i+1), J (s*r)*v r) - J (s*p i)*(w b (p (i+1))-w b (p i))| ≤ |s| * d*(w b (p (i+1))-w b (p i)) := by
    have hp : p (i+1) = p i+d := by simp [p,add_mul]
    have hle : p i ≤ p (i+1) := by linarith
    have cg : Continuous (fun r => J (s*p i)*v r) := continuous_const.mul cv
    have ch : Continuous (fun r => |s| * d*v r) := continuous_const.mul cv
    rw [← hi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    apply le_trans (intervalIntegral.abs_integral_le_integral_abs hle)
    apply intervalIntegral.integral_mono_on hle ((cf.sub cg).abs.intervalIntegrable _ _) (ch.intervalIntegrable _ _)
    intro r hr
    have hv : 0 ≤ v r := by
      have : 0 ≤ p i := by dsimp [p]; positivity
      exact div_nonneg (this.trans hr.1) (Real.sqrt_nonneg _)
    change |J (s*r)*v r - J (s*p i)*v r| ≤ _
    rw [← sub_mul, abs_mul, abs_of_nonneg hv]
    apply mul_le_mul_of_nonneg_right _ hv
    apply (lip _ _).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (abs_nonneg _)
  have aux (k : ℕ) : |(∫ r in 0..p k, J (s*r)*v r) - ∑ i ∈ Finset.range k, J (s*p i)*(w b (p (i+1))-w b (p i))| ≤ |s| * d*(w b (p k)-b) := by
    induction k with
    | zero => simp [p,w,Real.sqrt_sq hb.le]
    | succ k ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 (p k)) (cf.intervalIntegrable (p k) (p (k+1))), Finset.sum_range_succ, add_sub_add_comm]
      exact (abs_add_le ..).trans ((add_le_add ih (step k)).trans_eq (by ring))
  have pn : p n = a := by dsimp [p,d]; field_simp [Nat.ne_of_gt hn]
  simpa only [pn,Q,p,d,v] using aux n
