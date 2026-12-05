import Mathlib

/-!
# Wilkie's identity for exponentiation in the integers

Wilkie's polynomial identity with variable exponents, which disproves Tarski's
high school algebra conjecture, is proved in the question from the exponentiation
axioms. The question displays only the first rewriting steps, so the full
identity is reconstructed here: for all `x : ℤ` and `m n : ℕ`, writing
`A = 1+x`, `B = 1+x+x^2`, `C = 1+x^3`, `D = 1+x^2+x^4`,
`(A^m + B^m)^n * (C^n + D^n)^m = (A^n + B^n)^m * (C^m + D^m)^n`.
This is what is formalized, over the integers (the ring sort of the question's
two-sorted theory); the question's logical aspect (derivability in the theory `T`)
is not formalized, only the identity itself.

Source: https://mathoverflow.net/questions/288849

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_288849

theorem main : ∀ (x : ℤ) (m n : ℕ),
    ((1 + x) ^ m + (1 + x + x ^ 2) ^ m) ^ n * ((1 + x ^ 3) ^ n + (1 + x ^ 2 + x ^ 4) ^ n) ^ m =
    ((1 + x) ^ n + (1 + x + x ^ 2) ^ n) ^ m * ((1 + x ^ 3) ^ m + (1 + x ^ 2 + x ^ 4) ^ m) ^ n := by
  sorry

end OMA.S_mo_288849
