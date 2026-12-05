import Mathlib

/-!
# Solutions of sigma(sigma(n) - n) = n
The question asks how to compute the integers n with sigma(sigma(n) - n) = n
(OEIS A072868), where sigma is the sum-of-divisors function.

This file formalizes only a finite computation: for 0 < n <= 300, the equation
sigma(sigma(n) - n) = n holds exactly for n in {4, 8, 32, 128}. The general
question (a method for producing all solutions) is not formalized.

Source: https://mathoverflow.net/questions/119611

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_119611

open scoped ArithmeticFunction.sigma

theorem main : ∀ n : ℕ, 0 < n → n ≤ 300 →
    (σ 1 (σ 1 n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by sorry

end OMA.S_mo_119611
