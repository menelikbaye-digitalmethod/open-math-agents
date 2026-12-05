import Mathlib

/-!
# OEIS A214786: n with A214783(n) = n - 4 or n + 6 are prime

Source: https://oeis.org/A214786
Credit: Sudharsan Rajendiran

A214786 is the union of A214784 (numbers `n` such that `n - 4 = A214783(n)`) and A214785 (numbers
`k` such that `k + 6 = A214783(k)`), where A214783(n) is the smallest `k` such that `n` divides
`Fibonacci(k-1) + 3` (offset 1). The entry states that it is only a conjecture that these are all
primes; we state: every `n >= 1` with `A214783(n) = n - 4` or `A214783(n) = n + 6` is prime.

Conventions: A214783 is `sInf {k | 1 ≤ k ∧ n ∣ fib (k - 1) + 3}` with Mathlib's `Nat.fib`
(`fib 0 = 0`, `fib 1 = 1`), matching the data `1, 2, 1, 2, 4, 5, 13, ...`. The equations are read
in `ℤ`. (If no such `k` existed the `sInf` would be `0`, which could only equal `n - 4` for `n = 4`,
but `A214783(4) = 2`.)
-/

namespace OMA.S_oeis_a214786

/-- A214783(n): the smallest `k ≥ 1` such that `n ∣ F(k-1) + 3`. -/
noncomputable def A214783 (n : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ n ∣ Nat.fib (k - 1) + 3}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((A214783 n : ℤ) = (n : ℤ) - 4 ∨ (A214783 n : ℤ) = (n : ℤ) + 6) → n.Prime := by
  sorry

end OMA.S_oeis_a214786
