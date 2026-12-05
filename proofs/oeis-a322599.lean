import OMAStatements.S_oeis_a322599
import Mathlib

open OMA.S_oeis_a322599 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a322599.main := by
  have h (n : ℕ) : a (n+11) = a (n+10) + a (n+9) - 2 * a (n+6) + a (n+3) + a (n+2) - a (n+1) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12*q+r := ⟨n/12, n%12, by omega⟩
    interval_cases r <;>
    simp [a, c2, add_assoc, show ∀ c, (12*q+c)%12 = c%12 by omega,
      show ∀ c, (12*q+c)%2 = c%2 by omega] <;> ring
  constructor
  · rw [show ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : ℚ⟦X⟧) =
      X^10-X^9-X^8+2*X^5-X^2-X+1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first | linarith [h n] | norm_num [a, c2]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
