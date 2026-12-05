import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Logic.Function.Iterate

/-!
# A327966: The tamed arithmetic derivative eventually reaches zero

Source: https://oeis.org/A327966 (Antti Karttunen)
Credit: @Alienchisel

The map sends 0 and 1 to 0. For a larger number, it takes its arithmetic
derivative (A003415), then replaces the exponent of each prime p by
its remainder modulo p (A327938). This is the map A327965.
-/

namespace OMA.S_oeis_a327966

open scoped BigOperators

/-- The sum of the contributions of the prime factors to the arithmetic derivative. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Reduce each prime exponent in a positive integer modulo that prime. -/
def reducePrimeExponents (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % p)

/-- A327965, the tamed arithmetic derivative, including its values at 0 and 1. -/
def step (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else reducePrimeExponents (arithmeticDerivative n)

theorem main : ∀ n : ℕ, ∃ t : ℕ, Nat.iterate step t n = 0 := by
  sorry

end OMA.S_oeis_a327966
