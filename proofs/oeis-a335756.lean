import OMAStatements.S_oeis_a335756
import Mathlib

open OMA.S_oeis_a335756 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335756.main := by
  have h (n : ℕ) : a (n+6) = 2 * a (n+3) - a n := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3*q+r := ⟨n/3, n%3, by omega⟩
    interval_cases r <;>
    simp [a, add_assoc, show ∀ c, (3*q+c)%3 = c%3 by omega,
      show ∀ c, (3*q+c)/3 = q+c/3 by omega] <;> ring
  constructor
  · rw [show ((1 - X) ^ 2 * (1 + X + X ^ 2) ^ 2 : ℚ⟦X⟧) = 1 - 2*X^3 + X^6 by ring]
    ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), h] <;> norm_num [a] <;> ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
