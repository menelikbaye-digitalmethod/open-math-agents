import OMAStatements.S_oeis_a188484
import Mathlib

open OMA.S_oeis_a188484 ArithmeticFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188484.main) := fun h => h 550564 (by norm_num) ⟨101, by
  have : sigma 1 550564 = 1142337 := by
    rw [show 550564 = 2 ^ 2 * (7 ^ 2 * 53 ^ 2) by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (2 ^ 2) (7 ^ 2 * 53 ^ 2)),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (7 ^ 2) (53 ^ 2)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7),
      sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num [Finset.sum_range_succ]
  rw [sigma_one_apply] at this
  rw [abundance, ← Nat.cast_sum, this]
  norm_num⟩
