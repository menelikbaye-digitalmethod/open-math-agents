import OMAStatements.S_oeis_a096222
import Mathlib

open OMA.S_oeis_a096222 PowerSeries

lemma r (k : ℕ) : (a (k+4) : ℚ) - 6 * a (k+3) + 48 * a (k+1) - 64 * a k = 0 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k <;> simp [a, rectCount, Nat.cast_choose_two, Nat.mul_add_div, add_assoc] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a096222.main :=
  ⟨(eq_mul_inv_iff_mul_eq (by simp)).2 (by
    rw [show (1 - 2*X)*(1-4*X)*(1-8*X^2) = (1 - 6*X + 48*X^3 - 64*X^4 : ℚ⟦X⟧) by ring]
    ext (_|_|_|_|m) <;> simp [mul_sub, mul_add, A, mul_left_comm _ (C _), ← map_ofNat C, coeff_mul_X_pow', r] <;> norm_num [a, rectCount, Nat.choose]), fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    qify; simp; linarith [r k]⟩
