import OMAStatements.S_oeis_a247000
import Mathlib

open OMA.S_oeis_a247000 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247000.main) := by
  intro ⟨k, h⟩
  generalize a = f at *
  apply_fun coeff 7 at h
  simp [← map_ofNat C, -eq_intCast, show ((X-1)^2*(X^2+X+1):ℤ⟦X⟧)=1-X-X^3+X^4 by ring, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, k] at h
  linarith
