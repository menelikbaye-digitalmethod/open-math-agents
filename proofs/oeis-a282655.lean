import OMAStatements.S_oeis_a282655
import Mathlib

open OMA.S_oeis_a282655 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282655.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 7) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 7 (by norm_num)]
