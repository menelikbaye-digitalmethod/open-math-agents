import OMAStatements.S_oeis_a186740
import Mathlib

open OMA.S_oeis_a186740 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186740.main) := fun ⟨h1, _⟩ => by
  have hT1 : T 1 1 = 2 := by
    rw [T, show Finset.Icc 1 (1 + 1) = {1, 2} by decide, Finset.sum_pair (by decide),
      show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi - Real.pi / 3 by push_cast; ring]
    norm_num [Real.cos_pi_sub]
  have hc := congrArg (coeff (0 + 1)) (h1 1 le_rfl)
  rw [show den 1 = 1 - X by simp [den, Finset.sum_range_succ, sub_eq_add_neg], mul_sub, mul_one, map_sub,
    coeff_succ_mul_X, coeff_mk, coeff_mk] at hc
  norm_num [num, hT1, show T 0 1 = 1 by simp [T]] at hc
