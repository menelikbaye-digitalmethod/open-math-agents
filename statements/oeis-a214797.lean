import Mathlib

/-!
# OEIS A214797: numbers n such that n + 10 = A214795(n)

Source: https://oeis.org/A214797
Credit: Sudharsan Rajendiran

A214797 lists the numbers `n` such that `n + 10 = A214795(n)`, where A214795(n) is the smallest
`k ≥ 2` such that `n` divides `Fibonacci(k-1) + 21`. The entry says that it is still a conjecture
that these are all primes. We state: if `n + 10` is the least `k ≥ 2` with
`n ∣ Fibonacci(k-1) + 21`, then `n` is prime.

Conventions: `Nat.fib` is the Fibonacci sequence with `fib 0 = 0`, `fib 1 = 1`; the condition
`A214795(n) = n + 10` is stated as `IsLeast` of the set of admissible `k`, so no separate
existence claim is made.
-/

namespace OMA.S_oeis_a214797

/-- The set of `k ≥ 2` such that `n` divides `Fibonacci(k-1) + 21`. -/
def S (n : ℕ) : Set ℕ := {k : ℕ | 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 21}

theorem main : ∀ n : ℕ, IsLeast (S n) (n + 10) → n.Prime := by
  sorry

end OMA.S_oeis_a214797
