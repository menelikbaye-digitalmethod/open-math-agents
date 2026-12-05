import OMAReductions.R_mo_341476_R1

open OMA.S_mo_341476
open MeasureTheory Filter
open scoped Topology
theorem OMA.solution : OMA.R_mo_341476_R1.H3 := by
  intro f x h
  apply tendsto_integral_of_dominated_convergence (fun y => ‖core f x y‖)
  · intro n
    apply AEStronglyMeasurable.mul _ h.aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    unfold damp
    fun_prop
  · exact h.norm
  · intro n
    apply ae_of_all
    intro y
    have hle : damp n x y ≤ 1 := by
      unfold damp; apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (by positivity)
    have hp : 0 ≤ damp n x y := (Real.exp_pos _).le
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  · apply ae_of_all
    intro y
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-‖x-y‖)
    have hreal : Tendsto (fun n => damp n x y) atTop (𝓝 1) := by
      simpa only [damp,Function.comp_def,mul_zero,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hh
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const (core f x y)
