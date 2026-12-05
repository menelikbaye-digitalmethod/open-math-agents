import OMAStatements.S_oeis_a289262
import Mathlib

/-! Multiply the denominator by `(1+X)(1+X^7)` to get a polynomial (weights have period 7), read off a linear recurrence for the reciprocal's coefficients, and induct on a window of six consecutive increasing positive terms. -/

open PowerSeries OMA.S_oeis_a289262

theorem OMA.solution : type_of% @OMA.S_oeis_a289262.main := by
  have w n : weight (11/7) (n+7) = weight (11/7) n + 11 := by
    unfold weight
    rw [show (((n+7:ℕ):ℝ)+1)*(11/7) = (n+1)*(11/7)+11 by push_cast; ring, Int.floor_add_ofNat]
    simp
  have K : (1+X^1+X^7+X^8) * denominator (11/7) = X^2-X^1-X^1-X^3-X^3+X^4-X^5-X^5+X^6+X^6+1 := by
    ext n
    rcases n with _|_|_|_|_|_|_|_|m <;> simp [-pow_one, -npow_one, denominator, add_mul, coeff_X_pow_mul', w] <;> norm_num [weight]
    ring
  have e n := congrArg (coeff n) ((eq_mul_inv_iff_mul_eq (by norm_num [denominator, weight])).2 K)
  simp [-pow_one, -npow_one, add_mul, sub_mul, coeff_X_pow_mul', ← a.eq_1] at e
  set b := a (11/7)
  have e n := eq_sub_of_add_eq' (e n).symm
  have g n : 0<b n∧b n<b (n+1)∧b (n+1)<b (n+2)∧b (n+2)<b (n+3)∧b (n+3)<b (n+4)∧b (n+4)<b (n+5) := by
    induction n with
    | zero => simp [e]; norm_num
    | succ n ih => grind [e (n+6)]
  exact strictMono_nat_of_lt_succ fun n => (g n).2.1
