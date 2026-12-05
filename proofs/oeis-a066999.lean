import OMAStatements.S_oeis_a066999
import Mathlib

-- Credit: @ivillar (recurrence a(n+1) = 3a(n) + (n+1)^3)

open PowerSeries OMA.S_oeis_a066999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066999.main := by
  have s (n : ℕ) : a (n + 1) = 3 * a n + ((n : ℚ) + 1) ^ 3 := by
    unfold a
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ (3 : ℚ) n]
    push_cast
    field_simp
  have z : a 0 = 0 ∧ a 1 = 1 := by norm_num [a]
  ring_nf
  simp only [add_comm 1]
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, s, z] <;> ring
