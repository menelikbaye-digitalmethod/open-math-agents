import OMAReductions.R_oeis_a244272_R1
import Mathlib

open Asymptotics Filter

theorem OMA.solution : OMA.R_oeis_a244272_R1.H1 := by
  unfold OMA.R_oeis_a244272_R1.H1
  intro h
  have hc : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant / Real.log 2 :=
    div_pos (Real.exp_pos _) (Real.log_pos one_lt_two)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 *
      Real.log (n : ℝ)) atTop atTop :=
    hlog.const_mul_atTop hc
  have hu : Tendsto (fun n : ℕ => ((OMA.S_oeis_a244272.M n : ℕ) : ℝ)) atTop atTop :=
    h.symm.tendsto_atTop hv
  exact tendsto_natCast_atTop_iff.mp hu
