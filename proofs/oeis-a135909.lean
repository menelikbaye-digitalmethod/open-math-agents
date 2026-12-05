import OMAStatements.S_oeis_a135909
import Mathlib

open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135909.main) := by
  rintro ⟨h, g⟩
  have e := congrArg (coeff 8) g
  rw [show ((X - 1) * (3 * X ^ 3 - 1) : ℤ⟦X⟧) = X ^ 4 + X ^ 4 + X ^ 4 - X ^ 3 - X ^ 3 - X ^ 3 - X + 1 by ring,
    show (-X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : ℤ⟦X⟧) =
      X ^ 8 - X ^ 9 - X ^ 6 - X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 3 by ring] at e
  simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X] at e
  have := h 8 (by norm_num)
  norm_num at this e
  omega
