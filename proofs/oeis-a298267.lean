import OMAStatements.S_oeis_a298267
import Mathlib

open OMA.S_oeis_a298267 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a298267.main := by
  have h (n : ℕ) : a (n+9) = 2 * a (n+8) - a (n+7) + a (n+2) - 2 * a (n+1) + a n := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 7 ∧ n = 7*q+r := ⟨n/7, n%7, by omega⟩
    interval_cases r <;> simp only [a] <;> push_cast <;> ring_nf <;> omega
  constructor
  · rw [mul_assoc, show ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) : ℚ⟦X⟧) =
      -X^9+2*X^8-X^7+X^2-2*X+1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first
    | (have := congrArg (Int.cast (R := ℚ)) (h n)
       push_cast at this
       linarith)
    | norm_num [a]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
