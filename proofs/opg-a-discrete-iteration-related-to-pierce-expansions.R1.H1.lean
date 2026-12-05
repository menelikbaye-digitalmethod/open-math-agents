import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1
import Mathlib

open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

theorem OMA.solution : OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨4 * (C : ℝ), fun a b hb hba => ?_⟩
  have hap : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  set L : ℕ := Nat.log 2 a with hL
  have hpowL : 2 ^ L ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log a := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log a := by nlinarith
  have hsq : (L : ℝ) ^ 2 ≤ 4 * Real.log a ^ 2 := by nlinarith
  have hb' : (pierceLength a b : ℝ) ≤ (C : ℝ) * (L : ℝ) ^ 2 := by exact_mod_cast hC a b hb hba
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc (pierceLength a b : ℝ) ≤ (C : ℝ) * (L : ℝ) ^ 2 := hb'
    _ ≤ (C : ℝ) * (4 * Real.log a ^ 2) := mul_le_mul_of_nonneg_left hsq hC0
    _ = 4 * (C : ℝ) * Real.log a ^ 2 := by ring
