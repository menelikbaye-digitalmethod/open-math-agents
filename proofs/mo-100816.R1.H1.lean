import OMAReductions.R_mo_100816_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_100816_R1.H1 := by
  intro h k
  have h1 : (fun n : ℕ => (k : ℝ) ^ n) =o[atTop] (fun n : ℕ => ((k : ℝ) + 1) ^ n) :=
    isLittleO_pow_pow_of_lt_left (by positivity) (by linarith)
  refine h1.trans_isBigO ?_
  obtain ⟨M, hM⟩ := h (k + 1)
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  have hle := hM n hn
  push_cast at hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact hle
