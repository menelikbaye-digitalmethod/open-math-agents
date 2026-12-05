import OMAStatements.S_oeis_a320666
import Mathlib

open OMA.S_oeis_a320666 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320666.main) := by
  intro ⟨k, h⟩
  apply_fun coeff 10 at h
  simp [← map_ofNat C, -eq_intCast, show ((1-X)^3*(1+X+X^2)^2:ℤ⟦X⟧)=1-X-2*X^3+2*X^4+X^6-X^7 by ring, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', k] at h
  linarith
