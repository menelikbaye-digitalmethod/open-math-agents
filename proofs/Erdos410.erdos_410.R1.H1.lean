import OMAReductions.R_Erdos410_erdos_410_R1
import Mathlib

-- Original Lean proof by @LB3.

open ArithmeticFunction Filter

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R1.H1 := by
  intro H n hn
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := H n hn ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine (Nat.le_ceil b).trans ?_
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hk0, Real.rpow_natCast]
  exact_mod_cast hK k (by omega)
