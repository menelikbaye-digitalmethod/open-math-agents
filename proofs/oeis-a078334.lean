import OMAStatements.S_oeis_a078334
import Mathlib

-- Problem: A078334: Primes in A005728 (Farey sequence lengths)
-- The conjecture says 1 + sum_{i=1..n} phi(i) is prime for all n >= 1, but at n = 10 the value is
-- 33 = 3 * 11, not prime. Disproof by evaluating the finite sum and the primality.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078334.main) := by
  intro h
  have h10 := h 10 (by norm_num)
  have : OMA.S_oeis_a078334.A005728 10 = 33 := by
    decide +kernel
  rw [this] at h10
  exact absurd h10 (by norm_num)
