import OMAStatements.S_oeis_a355448
import Mathlib

open OMA.S_oeis_a355448

-- Both sides are multiplicative over the prime factors: |primePowerValue e| is the
-- indicator of 2e+1 being coprime to 6, and d(n^2) is the product of the 2e+1.
theorem OMA.solution : type_of% @OMA.S_oeis_a355448.main := fun n hn => by
  have d (e : ℕ) : (primePowerValue e).natAbs = if (2 * e + 1).Coprime 6 then 1 else 0 := by
    simp [primePowerValue, Nat.coprime_mul_iff_right (m := 2) (n := 3), Nat.coprime_comm (m := 3),
      Nat.prime_three.coprime_iff_not_dvd]
    split_ifs <;> omega
  rw [a307424, Nat.card_divisors (by positivity), ← Int.natAbsHom_apply, map_prod]
  simp [d, Nat.primeFactors_pow, Nat.factorization_pow, Finset.prod_ite_zero]
  simp only [Nat.coprime_prod_left_iff]
