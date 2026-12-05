import Mathlib

/-!
# OEIS A339621: Sum of Fibonacci divisors of n^2 + 1

Source: https://oeis.org/A339621
Credit: Sudharsan Rajendiran

A339621(n) (offset 0) is the sum of the Fibonacci divisors of `n^2 + 1`, a Fibonacci divisor being a
divisor that is a Fibonacci number, with the divisor 1 counted only once (1, 3, 6, 8, 1, 16, ...).
The entry conjectures: if the sum of the Fibonacci divisors of `m^2 + 1` is a Fibonacci number,
then this number belongs to A001906, i.e. it is `F(2n)` for some `n`. We state this conjecture.

Conventions: the sum runs over the divisors `d` of `m^2 + 1` (each counted once) for which
`d = Nat.fib j` for some `j` (Fibonacci numbers are `Nat.fib`); the search for `j` is bounded by
`j < d + 2`, which loses nothing since `Nat.fib j ≥ j - 1`.
-/

namespace OMA.S_oeis_a339621

/-- A339621(m): the sum of the divisors of `m^2 + 1` that are Fibonacci numbers. -/
def a (m : ℕ) : ℕ :=
  ∑ d ∈ (m ^ 2 + 1).divisors.filter (fun d => d ∈ (Finset.range (d + 2)).image Nat.fib), d

theorem main : ∀ m : ℕ, (∃ j : ℕ, a m = Nat.fib j) → ∃ n : ℕ, a m = Nat.fib (2 * n) := by
  sorry

end OMA.S_oeis_a339621
