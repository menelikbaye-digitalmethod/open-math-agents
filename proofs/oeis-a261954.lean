import OMAStatements.S_oeis_a261954
import Mathlib

open OMA.S_oeis_a261954 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261954.main := by
  have h (n : ℕ) : (a (n+7) : ℚ) = a (n+5) + a (n+3) - a (n+1) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4*q+r := ⟨n/4, n%4, by omega⟩
    interval_cases r <;>
    simp [a, add_assoc, show ∀ c, (4*q+c)%4 = c%4 by omega,
      show ∀ c, (4*q+c)%2 = c%2 by omega, show ∀ c, (4*q+c)/2 = 2*q+c/2 by omega] <;> ring
  constructor
  · rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) : ℚ⟦X⟧) = X^6 - X^4 - X^2 + 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first | linarith [h n] | norm_num [a]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact_mod_cast h k
