import OMAStatements.S_oeis_a192031
import Mathlib

open OMA.S_oeis_a192031 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a192031.main := by
  have g (c q : ℕ) : a (6 + c + 4 * q) = row (4 + ((c / 4 + q : ℕ) : ℚ)) (c % 4) := by
    unfold a
    rw [if_neg (by omega), if_neg (by omega), show 6 + c + 4 * q - 6 = c + 4 * q by omega,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  have r0 (n) (hn : 17 ≤ n) : a n - a (n-1) + a (n-2) - a (n-3) - 2*a (n-4) + 2*a (n-5) - 2*a (n-6) + 2*a (n-7) + a (n-8) - a (n-9) + a (n-10) - a (n-11) = 0 := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 6 + (11 + r) + 4 * q :=
      ⟨(n - 17) / 4, (n - 17) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    simp (disch := omega) only [show ∀ j ≤ 11, 6 + (11 + r) + 4 * q - j = 6 + (11 + r - j) + 4 * q by omega, g]
    interval_cases r <;> simp [row] <;> ring
  refine ⟨?_, fun n hn => by linarith [r0 n (by omega)]⟩
  rw [show ((1-X)^3 * (1+X)^2 * (1+X^2)^3 : ℚ⟦X⟧) = 1 - X^1 + X^2 - X^3 - C 2 * X^4 + C 2 * X^5 - C 2 * X^6 + C 2 * X^7 + X^8 - X^9 + X^10 - X^11 by simp only [map_ofNat]; ring,
    show (X^3 * (9 + 3*X^2 + 9*X^3 - 22*X^4 + 3*X^5 - 10*X^6 - 11*X^7 + 16*X^8 + 2*X^9 + 6*X^10 + 3*X^11 - 3*X^12 - 3*X^13) : ℚ⟦X⟧) =
    C 9 * X^3 + C 3 * X^5 + C 9 * X^6 - C 22 * X^7 + C 3 * X^8 - C 10 * X^9 - C 11 * X^10 + C 16 * X^11 + C 2 * X^12 + C 6 * X^13 + C 3 * X^14 - C 3 * X^15 - C 3 * X^16 by simp only [map_ofNat]; ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 17 with h | h
  · interval_cases n <;> simp [a, row] <;> norm_num
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [r0 n h]
