import OMAStatements.S_oeis_a007384
import Mathlib

open OMA.S_oeis_a007384 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a007384.main := by
  have h (n : ℕ) : a (n+10) = 3 * a (n+8) - 3 * a (n+6) + a (n+5) + a (n+4) - 2 * a (n+3) +
      a (n+1) := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp [a, b, c, add_assoc, show ∀ c, (2*i+c)/2 = i+c/2 by omega,
      show ∀ c, (2*i+c)%2 = c%2 by omega] <;> ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · rw [show ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) =
      X^9-2*X^7+X^6+X^5-3*X^4+3*X^2-1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | norm_num [a, b, c]
