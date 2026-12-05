import Mathlib

/-!
# The series sum of binom(2k,k)^4 / 256^k

The question uses Stirling's formula to assert that binom(2k,k)^4 / 256^k ~ 1/(pi^2 k^2), so that
the series sum_{k>=0} binom(2k,k)^4 / 256^k converges, and then asks for its exact value.

This file formalizes only the convergence assertion made in the question (the series of real
numbers is summable). The exact value, which is the actual question, is not claimed.

Source: https://mathoverflow.net/questions/432947
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_432947

theorem main : Summable (fun k : ℕ => ((Nat.choose (2 * k) k : ℝ) ^ 4) / 256 ^ k) := by
  sorry

end OMA.S_mo_432947
