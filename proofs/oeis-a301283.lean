import OMAStatements.S_oeis_a301283
import Mathlib

/-!
# A301283: the conjectured package is inconsistent

The coefficient of `X ^ 10` in the generating-function identity is `-1`,
while the claimed recurrence at `n = 10` says that same coefficient is `0`.
-/

open OMA.S_oeis_a301283 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301283.main) := by
  intro ⟨h, k, _⟩
  apply_fun coeff 10 at h
  simp [← map_ofNat C, -eq_intCast, sq, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', k] at h
  linarith
