import OMAStatements.S_oeis_a284181
import Mathlib

open OMA.S_oeis_a284181 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284181.main) := by
  rintro ⟨g, r⟩
  generalize a = f at g r
  rw [show ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : ℤ⟦X⟧)
    = 1 - X - 16 * X ^ 4 + 16 * X ^ 5 by ring] at g
  simp only [← map_ofNat (C (R := ℤ))] at g
  have c := congrArg (coeff 13) g
  simp [-eq_intCast, mul_add, mul_sub, ← mul_assoc, pow_succ, coeff_X, coeff_one] at c
  have t := r 13 (by norm_num)
  norm_num at t
  linarith
