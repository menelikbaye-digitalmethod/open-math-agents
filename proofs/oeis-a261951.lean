import OMAStatements.S_oeis_a261951
import Mathlib

open OMA.S_oeis_a261951 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261951.main := by
  have h (n : ℕ) : (a (n+11) : ℤ) = a (n+9) + a (n+3) - a (n+1) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ n = 8*q+r := ⟨n/8, n%8, by omega⟩
    interval_cases r <;>
    simp [a, inc, add_assoc, show ∀ c, (8*q+c)%8 = c%8 by omega,
      show ∀ c, (8*q+c)%2 = c%2 by omega] <;> ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : ℤ⟦X⟧) = X^10 - X^8 - X^2 + 1
      by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | simp [a, inc]
