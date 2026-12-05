import Mathlib

/-!
# Roots of a real quadratic inside the unit disc, in terms of its coefficients
The question asks for the restrictions on the coefficients that make all roots of a
polynomial with real coefficients of degree two (and three) lie inside the unit disc.
This file formalizes the degree-two case only: for real `a > 0`, `b`, `c`, every complex
root of `a z^2 + b z + c` has modulus less than one if and only if `|c| < a` and
`|b| < a + c` (the Schur-Cohn / Jury conditions for a quadratic).
The degree-three case is not formalized.

Source: https://mathoverflow.net/questions/132859

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_132859

theorem main : ∀ a b c : ℝ, 0 < a →
    ((∀ z : ℂ, (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      (|c| < a ∧ |b| < a + c)) := by sorry

end OMA.S_mo_132859
