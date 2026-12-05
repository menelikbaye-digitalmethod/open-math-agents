import Mathlib

/-!
# A364003: Integers K such that PSL_2(K) is a K_4-simple group, i.e., |PSL_2(K)| has 4 distinct prime divisors.

Source: https://oeis.org/A364003
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A364003 (Lixin Zheng, Jul 01 2023): This sequence is
conjectured to be infinite, see Bugeaud, Cao, & Mignotte.

Conventions:
* The sequence has offset 1 (data 11, 13, 16, 19, 23, 25, 27, 31, 32, 37, 47, 49, ...).
* K ranges over the prime powers (`IsPrimePow`, the orders of finite fields). |PSL_2(K)| = K(K^2 -
  1)/gcd(2, K - 1) (an exact division), and the defining condition is that this order has exactly
  4 distinct prime divisors (`Nat.primeFactors`, card 4); `infinite` is `Set.Infinite`.
-/

namespace OMA.S_oeis_a364003

/-- The conjecture recorded in A364003. -/
theorem main : Set.Infinite {K : ℕ | IsPrimePow K ∧
    (K * (K ^ 2 - 1) / Nat.gcd 2 (K - 1)).primeFactors.card = 4} := by
  sorry

end OMA.S_oeis_a364003
