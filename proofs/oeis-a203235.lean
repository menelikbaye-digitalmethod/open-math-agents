import OMAStatements.S_oeis_a203235
import Mathlib

/-!
# A203235: Mathar's recurrence and generating function

Writing `n = 4 q + r`, the pair `products (4 q)` determines the three values `a n`, `a (n + 4)`,
`a (n + 8)` by unfolding at most eleven steps, and the recurrence is a polynomial identity in that
pair. The generating function is the recurrence read coefficientwise, with the first eight
coefficients evaluated.
-/

open OMA.S_oeis_a203235 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203235.main := by
  have h (n : ℕ) : a (n + 8) = 6 * a (n + 4) - 9 * a n := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega⟩
    rcases hp : products (4 * q) with ⟨p, e⟩
    interval_cases r <;>
    simp [a, products, digit, hp, add_assoc, show ∀ c, (4 * q + c) % 4 = c % 4 by omega] <;> ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h (k + 1)
  · rw [mul_comm]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
      -eq_intCast] <;>
    first | linarith [h n] | simp [a, products, digit]
