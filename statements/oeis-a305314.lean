import Mathlib

/-!
# Odd Fibonacci Markoff triples (OEIS A305314)

Source: https://oeis.org/A305314
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

A305314 concerns second members of ordered Markoff triples and the uniqueness conjecture for the
associated binary quadratic forms. The entry discusses triples whose largest members are odd-indexed
Fibonacci numbers. A classical infinite family is

`(1, Fibonacci(2n+1), Fibonacci(2n+3))`,

which satisfies the Markoff equation `x^2+y^2+z^2=3*x*y*z` with `x=1`.

Formalized: every member of this infinite odd-Fibonacci family is an ordered Markoff triple. NOT
formalized: the Markoff uniqueness conjecture, the classification of all Markoff triples, the binary
quadratic-form interpretation, or the assertion that every odd-indexed Fibonacci number occurs only
as the largest member of such a triple with smallest member `1`.
-/

namespace OMA.S_oeis_a305314

/-- Every consecutive pair of odd-indexed Fibonacci numbers gives an ordered Markoff triple with
first member `1`. -/
theorem main : ∀ n : ℕ,
    1 ≤ Nat.fib (2 * n + 1) ∧
    Nat.fib (2 * n + 1) ≤ Nat.fib (2 * n + 3) ∧
    1 ^ 2 + Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n + 3) ^ 2 =
      3 * 1 * Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3) := by
  sorry

end OMA.S_oeis_a305314
