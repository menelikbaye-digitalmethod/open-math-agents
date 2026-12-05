import OMAStatements.S_oeis_a289921
import Mathlib

namespace OMA.S_oeis_a289921

open PowerSeries

lemma D : (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12) * denominator = 1 - C (2 : ℤ) * X ^ 10 - X ^ 11 := by
  ext n
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one, coeff_X_pow, denominator, coeff_mk, weight]
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have : 9 * ((m:ℤ) + 12 + 1) / 10 = 9 * (↑m + 2 + 1) / 10 + 9 ∧ 9 * ((m:ℤ) + 11 + 1) / 10 = 9 * (↑m + 1 + 1) / 10 + 9 ∧ 9 * ((m:ℤ) + 10 + 1) / 10 = 9 * (↑m + 1) / 10 + 9 := by omega
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [pow_add, h, this] <;> ring

lemma rec (n : ℕ) : a n = coeff n (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12 : PowerSeries ℤ) + 2 * (if 10 ≤ n then a (n - 10) else 0) + (if 11 ≤ n then a (n - 11) else 0) := by
  have := congrArg (coeff n) (by linear_combination invOfUnit denominator 1 * D - (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12) * mul_invOfUnit denominator 1 (by simp [denominator, weight]) :
    (1 + C 2 * X ^ 1 + X ^ 2 - X ^ 10 - C 2 * X ^ 11 - X ^ 12 : PowerSeries ℤ) = invOfUnit denominator 1 - C 2 * (X ^ 10 * invOfUnit denominator 1) - X ^ 11 * invOfUnit denominator 1)
  simp only [map_sub, coeff_C_mul, coeff_X_pow_mul'] at this ⊢
  unfold a
  split_ifs at this ⊢ <;> linarith

end OMA.S_oeis_a289921

open OMA.S_oeis_a289921 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a289921.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have r := rec
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_one] at r
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  norm_num at r0 r1 r2
  rw [r]
  split_ifs <;> subst_vars <;> norm_num [r0, r1, r2] <;> first | omega | linarith [ih (n - 10) (by omega), ih (n - 11) (by omega)]
