import OMAStatements.S_oeis_a388268
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction OMA.S_oeis_a388268
open scoped ArithmeticFunction.sigma

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388268.main) := by
  intro h
  have e (k : ℕ) : σ k 26900273673 =
      (1+3^k+9^k)*(1+7^k+49^k)*(1+13^k+169^k)*(1+61^k+3721^k)*(1+97^k) := by
    have m := @isMultiplicative_sigma k
    rw [show (26900273673 : ℕ) = 3^2*7^2*13^2*61^2*97^1 by norm_num,
      m.map_mul_of_coprime (by norm_num), m.map_mul_of_coprime (by norm_num),
      m.map_mul_of_coprime (by norm_num), m.map_mul_of_coprime (by norm_num)]
    iterate 5 rw [sigma_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_mul, zero_add, pow_zero, one_pow]
    norm_num only
  have s := e 1
  have c := e 0
  rw [sigma_one_apply] at s
  rw [sigma_zero_apply] at c
  norm_num only at s c
  have := h 26900273673 (by norm_num only) (by
    unfold abNum
    rw [s, c]
    norm_num)
  rw [s] at this
  omega
