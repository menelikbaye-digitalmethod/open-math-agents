import Mathlib

/-!
# The sum of distinct prime divisors inside a prime gap

Source: https://mathoverflow.net/questions/376217
Author: Augusto Santi

The proposed estimate concerns the sum of the distinct prime divisors
of the product of all integers strictly between consecutive primes.
The index in the estimate starts at one. The empty product has no
prime divisors, so its contribution is zero.
-/

open Asymptotics Filter Finset

namespace OMA.S_mo_376217

noncomputable def gapProduct (n : ℕ) : ℕ :=
  ∏ m ∈ Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n), m

noncomputable def primeDivisorSum (n : ℕ) : ℝ :=
  ∑ p ∈ (gapProduct n).primeFactors, (p : ℝ)

theorem main :
    (fun n : ℕ => primeDivisorSum n -
      2 * (n : ℝ) * Real.log (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_mo_376217
