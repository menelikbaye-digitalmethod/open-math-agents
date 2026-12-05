import OMAStatements.S_oeis_a006172
import Mathlib

open OMA.S_oeis_a006172 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a006172.main := by
  have c (n m : ℕ) : ((Nat.fib (2*n+(m+4)) : ℕ) : ℚ) =
      3*Nat.fib (2*n+(m+2)) - Nat.fib (2*n+m) := by
    simp only [← add_assoc, Nat.fib_add_two]
    push_cast
    ring
  have e : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X ^ 2 - X - 1) * (X ^ 2 - 3 * X + 1)) =
      4 - 10 * X - X ^ 2 + 9 * X ^ 3 - 3 * X ^ 4 := by
    rw [show ((X - 1) * (X ^ 2 - X - 1) * (X ^ 2 - 3 * X + 1) : ℚ⟦X⟧) =
      X^5-5*X^4+7*X^3-X^2-3*X+1 by ring]
    ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), a, L, add_assoc, c] <;> ring
  refine ⟨fun h => ?_, e⟩
  rw [e] at h
  have := congrArg (coeff 0) h
  simp [← map_ofNat (C : ℚ →+* _)] at this
