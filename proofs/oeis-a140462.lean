import OMAStatements.S_oeis_a140462
import Mathlib

open OMA.S_oeis_a140462 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a140462.main := by
  rw [show ((X - 1) ^ 4 * (X ^ 2 + X + 1) ^ 2 : ℚ⟦X⟧) =
    X^8-2*X^7+X^6-2*X^5+4*X^4-2*X^3+X^2-2*X+1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℚ →+* _)] <;>
  first
  | (obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3*q+r := ⟨n/3, n%3, by omega⟩
     interval_cases r <;>
     simp [a, add_assoc, show ∀ c, (3*q+c)%3 = c%3 by omega,
       show ∀ c, (3*q+c)/3 = q+c/3 by omega] <;> ring)
  | norm_num [a]
