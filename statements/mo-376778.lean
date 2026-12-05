import Mathlib

/-!
# Fibonacci products: the identity quoted in the question

The question states that `F_{2n} F_{2n+2} = F_{2n+1}^2 - 1 = F_{2n-1} F_{2n+3} - 2`, which
gives infinitely many triples of consecutive integers that are products of Fibonacci numbers.
This file formalizes exactly this stated identity (for every `n ≥ 1`, in `ℤ`, with Mathlib's
`Nat.fib`, `fib 1 = fib 2 = 1`). The open questions about runs of four or more consecutive
integers in the set of Fibonacci products, and the computed runs, are not formalized.

Source: https://mathoverflow.net/questions/376778

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_376778

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib (2 * n) : ℤ) * (Nat.fib (2 * n + 2) : ℤ) = (Nat.fib (2 * n + 1) : ℤ) ^ 2 - 1) ∧
    ((Nat.fib (2 * n + 1) : ℤ) ^ 2 - 1 =
      (Nat.fib (2 * n - 1) : ℤ) * (Nat.fib (2 * n + 3) : ℤ) - 2) := by
  sorry

end OMA.S_mo_376778
