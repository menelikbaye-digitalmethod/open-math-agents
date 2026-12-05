import Mathlib

/-!
# A167023: Fibonacci numbers where both neighbors are semiprimes

Source: https://oeis.org/A167023
Credit: @jarrettbranch

A167023 lists the Fibonacci numbers `F` such that both neighbors `F - 1` and `F + 1` are
semiprimes: `5, 34, 144, 46368`. The entry records (Charles R Greathouse IV): *I conjecture that
this sequence is finite.*

Conventions:
* The Fibonacci numbers are `Nat.fib n`. A semiprime is a product of exactly two primes, counted
  with multiplicity, i.e. `ArithmeticFunction.cardFactors m = 2` (`Ω(m) = 2`). Every Fibonacci
  number with semiprime neighbors is at least `5`, so `F - 1` is never truncated.
-/

namespace OMA.S_oeis_a167023

/-- `m` is a semiprime: `Ω(m) = 2`. -/
def IsSemiprime (m : ℕ) : Prop := ArithmeticFunction.cardFactors m = 2

/-- The terms of A167023: Fibonacci numbers `F` with `F - 1` and `F + 1` both semiprimes. -/
def terms : Set ℕ := {F | (∃ n : ℕ, F = Nat.fib n) ∧ IsSemiprime (F - 1) ∧ IsSemiprime (F + 1)}

/-- Greathouse's conjecture (OEIS A167023): the sequence is finite. -/
theorem main : terms.Finite := by
  sorry

end OMA.S_oeis_a167023
