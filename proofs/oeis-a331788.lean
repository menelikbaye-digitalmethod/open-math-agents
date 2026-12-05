import OMAStatements.S_oeis_a331788
import Mathlib

open OMA.S_oeis_a331788 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a331788.main := by
  have h (n : ℕ) : a (n+11) = a (n+10) + 10 * a (n+2) - 10 * a (n+1) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ n = 9*q+r := ⟨n/9, n%9, by omega⟩
    interval_cases r <;>
    simp [a, add_assoc, pow_succ, show ∀ c, (9*q+c)%9 = c%9 by omega,
      show ∀ c, (9*q+c)/9 = q+c/9 by omega] <;> ring
  constructor
  · rw [show ((1 - X) * (1 - 10 * X ^ 9) : ℤ⟦X⟧) = 1 - X - 10*X^9 + 10*X^10 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | norm_num [a]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h k
