import OMAStatements.S_oeis_a145920
import Mathlib

open OMA.S_oeis_a145920 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a145920.main := by
  have h (n : ℕ) : a (n+10) = a (n+9) + 4 * a (n+8) - 4 * a (n+7) - 6 * a (n+6) + 6 * a (n+5) +
      4 * a (n+4) - 4 * a (n+3) - a (n+2) + a (n+1) := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp [a, x, add_assoc, pow_add, pow_mul, show ∀ c, (2*i+c)/2 = i+c/2 by omega] <;> ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
  · rw [show ((1 + X) ^ 4 * (1 - X) ^ 5 : ℚ⟦X⟧) =
      -X^9+X^8+4*X^7-4*X^6-6*X^5+6*X^4+4*X^3-4*X^2-X+1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first | linarith [h n] | norm_num [a, x]
