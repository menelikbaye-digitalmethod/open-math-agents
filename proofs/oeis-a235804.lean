import OMAStatements.S_oeis_a235804
import Mathlib

open OMA.S_oeis_a235804 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a235804.main := by
  constructor
  · intro n hn
    rw [show (fun k => A n k) = fun k : ℕ => ((n:ℤ)-2) + (k:ℤ) * 2^(n-3) from rfl]
    generalize (n:ℤ) - 2 = u
    generalize (2:ℤ)^(n-3) = w
    ext (_ | _ | k) <;>
    simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_C, -eq_intCast] <;> ring
  · intro k
    rw [show (fun m => A (m+3) k) = fun m : ℕ => ((m:ℤ)+1) + (k:ℤ)*2^m by
      funext m
      simp [A]
      ring]
    generalize (k:ℤ) = κ
    ext (_ | _ | _ | m) <;>
    simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;> ring
