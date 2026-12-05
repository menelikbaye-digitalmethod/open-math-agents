import Mathlib

/-!
# Sums of consecutive primes equal to the product of their endpoints

Source: https://mathoverflow.net/questions/170350
Author: Shivam Patel

The first question asks whether there are infinitely many such pairs.
The pair records the two prime indices, and the interval sum includes
both endpoints. The second question has a negative answer: no partner
exists for 11. Trial division and an inclusive running sum check all primes
from 11 through 499. For a prime q ≥ 500, the 22nd Ramanujan prime is below
the 88th prime (Sondow, https://arxiv.org/abs/0907.5232), which is below 500.
Thus (q / 2, q] alone contains at least 22 primes, whose sum exceeds 11q.
-/

open Finset

namespace OMA.S_mo_170350

noncomputable def primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

theorem main :
    {ij : ℕ × ℕ | ij.1 < ij.2 ∧
      (∑ i ∈ Icc ij.1 ij.2, primeAt i) = primeAt ij.1 * primeAt ij.2}.Infinite := by
  sorry

end OMA.S_mo_170350
