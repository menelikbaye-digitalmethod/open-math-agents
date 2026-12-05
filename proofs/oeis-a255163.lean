import OMAStatements.S_oeis_a255163
import Mathlib

open OMA.S_oeis_a255163 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a255163.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, AB]
    ring
  · ext (_ | _ | n) <;>
    simp [pow_succ, mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), a, AB] <;> ring
