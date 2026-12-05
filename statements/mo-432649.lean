import Mathlib

/-!
# An approach to the prime number theorem with Rademacher variables and a recursive formula for the prime counting function

Source: https://mathoverflow.net/questions/432649
Credit: @zarnab222-dev

On the divisor graph with vertices 1, ..., n and degrees deg(v) = pi(n/v) + omega(v), the asker proves that
the degree-weighted mean of the spins (-1)^Omega(v) vanishes and concludes, as a consequence, a formula for the
prime counting function: pi(n) = - sum over v = 2, ..., n of (pi(n/v) + omega(v)) (-1)^Omega(v).
This file states that formula for every natural number n (for n = 0 and n = 1 both sides are 0).
Conventions: n / v is floor division (pi(n/v) depends only on the floor), omega(v) is the number of distinct
prime factors of v (the source writes of n, an evident slip, since omega(v) is the degree contribution of v),
Omega(v) is the number of prime factors counted with multiplicity (ArithmeticFunction.cardFactors).
-/

namespace OMA.S_mo_432649

theorem main : ∀ n : ℕ, (Nat.primeCounting n : ℤ) =
    - ∑ v ∈ Finset.Icc 2 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
        (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) := by
  sorry

end OMA.S_mo_432649
