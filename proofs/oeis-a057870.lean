import OMAStatements.S_oeis_a057870
import Mathlib

open OMA.S_oeis_a057870 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a057870.main := by
  have r0 (n) (hn : 13 ≤ n) : a n - 2*a (n-2) - a (n-3) + a (n-4) + 2*a (n-5) - a (n-6) - a (n-7) + 2*a (n-8) + a (n-9) - a (n-10) - 2*a (n-11) + a (n-13) = 0 := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = (13 + r) + 6 * q :=
      ⟨(n - 13) / 6, (n - 13) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    simp (disch := omega) only [show ∀ j ≤ 13, 13 + r + 6 * q - j = 13 + r - j + 6 * q by omega]
    simp only [a, Nat.add_mul_mod_self_left]
    interval_cases r <;> simp <;> ring
  refine ⟨?_, fun n hn => by linarith [r0 n (by omega)]⟩
  rw [show ((1-X)^4*(1+X)^3*(1-X+X^2)*(1+X+X^2)^2 : ℚ⟦X⟧) = 1 - C 2 * X^2 - X^3 + X^4 + C 2 * X^5 - X^6 - X^7 + C 2 * X^8 + X^9 - X^10 - C 2 * X^11 + X^13 by simp only [map_ofNat]; ring,
    show (X^2*(1+3*X+12*X^2+21*X^3+27*X^4+28*X^5+31*X^6+25*X^7+18*X^8+11*X^9+3*X^10) : ℚ⟦X⟧) =
    X^2 + C 3 * X^3 + C 12 * X^4 + C 21 * X^5 + C 27 * X^6 + C 28 * X^7 + C 31 * X^8 + C 25 * X^9 + C 18 * X^10 + C 11 * X^11 + C 3 * X^12 by simp only [map_ofNat]; ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> simp [a] <;> norm_num
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [r0 n h]
