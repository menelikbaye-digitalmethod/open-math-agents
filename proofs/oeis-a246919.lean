import OMAStatements.S_oeis_a246919
import Mathlib

open OMA.S_oeis_a246919 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a246919.main) := by
  intro ⟨k, h⟩
  apply_fun coeff 16 at h
  simp [show ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3 : ℤ⟦X⟧) = 1 - 3 * X ^ 4 + 3 * X ^ 8 - X ^ 12 by ring, ← map_ofNat C, -eq_intCast, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', k] at h
  linarith
