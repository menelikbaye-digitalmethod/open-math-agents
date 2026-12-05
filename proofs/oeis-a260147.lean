import OMAStatements.S_oeis_a260147
import Mathlib

-- For m = 2^n the j-th first binomial cancels the (n-1-j)-th second one, leaving the term j = n, which is 1.
-- For a prime p > 3 only the divisors 1 and p contribute, giving p and 1.

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a260147.main := by
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold OMA.S_oeis_a260147.a
    rw [if_neg (by positivity), Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ]
    have hdiv : ∀ j ≤ n + 1, 2 ^ (n + 1) / 2 ^ j = 2 ^ (n + 1 - j) := fun j hj =>
      Nat.pow_div hj (by norm_num)
    have hlast : 1 < 2 * 2 ^ (n + 1) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmain : ∑ j ∈ range (n + 1), ((Nat.choose (2 * 2 ^ j) (2 ^ (n + 1) / 2 ^ j - 1) : ℤ) +
        (-1) ^ (2 ^ (n + 1) / 2 ^ j + 1) * (Nat.choose (2 ^ (n + 1) / 2 ^ j) (2 * 2 ^ j - 1) : ℤ)) = 0 := by
      have h1 : ∑ j ∈ range (n + 1), ((Nat.choose (2 * 2 ^ j) (2 ^ (n + 1) / 2 ^ j - 1) : ℤ)) =
          ∑ j ∈ range (n + 1), (Nat.choose (2 ^ (n + 1) / 2 ^ j) (2 * 2 ^ j - 1) : ℤ) := by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := by have := mem_range.1 hj; omega
        rw [hdiv _ (by omega), hdiv _ (by omega), ← pow_succ', ← pow_succ',
          show n + 1 - 1 - j + 1 = n + 1 - j by omega,
          show n + 1 - (n + 1 - 1 - j) = j + 1 by omega]
      rw [sum_add_distrib, h1, ← sum_add_distrib]
      refine sum_eq_zero fun j hj => ?_
      have hj' : j ≤ n := by have := mem_range.1 hj; omega
      rw [hdiv j (by omega), show n + 1 - j = (n - j) + 1 by omega]
      have : Odd (2 ^ (n - j + 1) + 1) := by
        rw [pow_succ']; exact odd_two_mul_add_one _
      rw [this.neg_one_pow]
      ring
    rw [hmain, Nat.div_self (by positivity), Nat.choose_eq_zero_of_lt hlast]
    simp
  · intro p hp h3
    unfold OMA.S_oeis_a260147.a
    rw [if_neg hp.ne_zero, hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one,
      Nat.choose_eq_zero_of_lt (show 2 * 1 < p - 1 by
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        omega),
      Nat.choose_eq_zero_of_lt (show 1 < 2 * p - 1 by omega)]
    have : Even (p + 1) := (hp.odd_of_ne_two (by omega)).add_one
    rw [this.neg_one_pow]
    simp
    try ring
