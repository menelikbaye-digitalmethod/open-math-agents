import OMAStatements.S_oeis_a110668
import Mathlib

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a110668 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110668.main := by
  rw [G, show ((X ^ 2 - X + 1) ^ 2 * (X - 1) ^ 3 : ℚ⟦X⟧) =
    X^7-5*X^6+12*X^5-18*X^4+18*X^3-12*X^2+5*X-1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℚ →+* _)] <;>
  first
  | (obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6*q+r := ⟨n/6, n%6, by omega⟩
     interval_cases r <;>
     simp [arr, a0, per, add_assoc, show ∀ c, (6*q+c)%6 = c%6 by omega] <;> ring)
  | norm_num [arr, a0, per]
