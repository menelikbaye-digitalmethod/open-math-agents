import OMAStatements.S_oeis_a230550
import Mathlib

set_option maxHeartbeats 1000000 in
open OMA.S_oeis_a230550 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230550.main := by
  have Cl (m : ℕ) : col (m+2) = (m+2)/2 := by
    induction m with
    | zero => simp [col]
    | succ m ih =>
      show col (m+2) + (if 4 ≤ m+3 ∧ (m+3) % 2 = 0 then 1 else 0) = (m+3)/2
      rw [ih]
      split_ifs <;> omega
  have Rw (m : ℕ) : row m = m/3 := by
    induction m with
    | zero => simp [row]
    | succ m ih =>
      show row m + (if 3 ≤ m+1 ∧ (m+1) % 3 = 0 then 1 else 0) = (m+1)/3
      rw [ih]
      split_ifs <;> omega
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : ℚ⟦X⟧) =
    -X^11+X^9+X^8-X^6+X^5-X^3-X^2+1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℚ →+* _)] <;>
  first
  | (obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6*q+r := ⟨n/6, n%6, by omega⟩
     interval_cases r <;>
     simp [a, Cl, Rw, add_assoc, show ∀ c, ¬ 6*q+(c+2) < 2 by omega,
       show ∀ c, (6*q+c)/2 = 3*q+c/2 by omega, show ∀ c, (6*q+c)/3 = 2*q+c/3 by omega,
       show ∀ c, (6*q+c)%2 = c%2 by omega, show ∀ c, (6*q+c)%3 = c%3 by omega] <;> ring)
  | norm_num [a, col, row]
