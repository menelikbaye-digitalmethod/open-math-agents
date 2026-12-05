import OMAStatements.S_oeis_a322598
import Mathlib

open OMA.S_oeis_a322598 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a322598.main := by
  have h (n : ℕ) : a (n+7) = a (n+6) + a (n+5) - a (n+3) - a (n+2) + a (n+1) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6*q+r := ⟨n/6, n%6, by omega⟩
    interval_cases r <;> simp only [a] <;> push_cast <;> ring_nf <;> omega
  constructor
  · rw [show ((1 - X) ^ 3 * (1 + X) * (1 + X + X ^ 2) : ℚ⟦X⟧) = -X^6+X^5+X^4-X^2-X+1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first
    | (have := congrArg (Int.cast (R := ℚ)) (h n)
       push_cast at this
       linarith)
    | norm_num [a]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
