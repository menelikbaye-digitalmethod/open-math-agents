import OMAStatements.S_mo_102590
import Mathlib
open Filter Topology Asymptotics OMA.S_mo_102590
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_102590.main := by
  intro c a L R z U hz hc hU hpos hp ha hdiv hL hR herr G t
  let d := fun n => Real.sqrt (a n)
  let s := fun n => t / d n
  let x := fun n => z * Real.exp (s n)
  have hd n : 0 < d n := Real.sqrt_pos.2 (ha n)
  have hd2 n : d n ^ 2 = a n := Real.sq_sqrt (ha n).le
  have hs : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hdiv)
  have hx : Tendsto x atTop (𝓝 z) := by simpa [x] using (Real.continuous_exp.continuousAt.tendsto.comp hs).const_mul z
  have hG : AnalyticAt ℝ G 0 := by
    apply AnalyticAt.comp (g := L) (f := fun s : ℝ => z * Real.exp s)
    · simpa using hL z (mem_of_mem_nhds hU)
    · exact analyticAt_const.mul analyticAt_rexp
  have H := hG.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have H' : (fun y => G y - (G 0 + y*deriv G 0 + y^2*(deriv (deriv G) 0/2))) =O[𝓝 0] fun y => ‖y‖^3 := by
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_succ, Nat.factorial, smul_eq_mul] using H
  have Hs := (isBigO_refl a atTop).mul (H'.comp_tendsto hs)
  have Hb : Tendsto (fun n => a n * ‖s n‖^3) atTop (𝓝 0) := by
    have he n : a n * ‖s n‖^3 = |t|^3 / d n := by
      rw [← hd2 n]; simp [s, Real.norm_eq_abs, abs_of_pos (hd n)]; field_simp <;> ring
    simp_rw [he]; exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hdiv)
  have HT := Hs.trans_tendsto Hb
  let E := fun n y => Real.log (part c n y) - a n * L y - R y
  have hE (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 z)) : Tendsto (fun n => E n (w n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp herr ε hε, hw hU] with n hn hmem
    simpa [E, dist_comm] using hn (w n) hmem
  have HR := ((hR z (mem_of_mem_nhds hU)).continuousAt.tendsto.comp hx).sub_const (R z)
  have HH := (((HT.add HR).add (hE x hx)).sub (hE _ tendsto_const_nhds)).add_const (deriv (deriv G) 0*t^2/2)
  simp only [sub_self, add_zero, zero_add] at HH
  have Hlog : Tendsto (fun n => Real.log (part c n (x n)) - Real.log (part c n z) - t*d n*deriv G 0) atTop (𝓝 (deriv (deriv G) 0*t^2/2)) := by
    apply HH.congr; intro n
    simp [E, G, x, s, ← hd2 n]; field_simp [(hd n).ne'] <;> ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp Hlog).congr
  intro n
  simp only [Function.comp_apply, Real.exp_sub, Real.exp_log (hp n z hz), Real.exp_log (hp n (x n) (mul_pos hz (Real.exp_pos _)))]
  unfold part
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [x, mul_pow, ← Real.exp_nat_mul, s, mul_sub, Real.exp_sub, Nat.cast_add, Nat.cast_one]
  change _ = _ * (Real.exp (t * (((j.val : ℝ)+1)/d n)) / Real.exp (t*(d n*deriv G 0)))
  rw [show t * (((j.val : ℝ)+1)/d n) = ((j.val : ℝ)+1)*(t/d n) by ring, mul_assoc t (d n)]
  ring
