import OMAStatements.S_oeis_a182097
import Mathlib

open PowerSeries OMA.S_oeis_a182097 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  have hQ : (1 - (X : PowerSeries ℤ) ^ 2 - X ^ 3 : PowerSeries ℤ) = 1 - X ^ 2 - X ^ 3 := by ring
  rw [hQ]
  ext m
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp only [show n + 3 - 2 = n + 1 by omega, show 2 ≤ n + 3 by omega, show n + 3 - 3 = n by omega, show 3 ≤ n + 3 by omega, show n + 3 ≠ 0 by omega, if_true, if_false]
    rw [d]
    try simp only [add_zero]
    ring
