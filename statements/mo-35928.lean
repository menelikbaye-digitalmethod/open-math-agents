import Mathlib

/-!
# The harmonic mean of two positive variables

Source: https://mathoverflow.net/questions/35928

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The harmonic mean in the question is positive and at most the arithmetic
mean, with equality exactly when the inputs agree. This deterministic
support bound applies to positive gamma variables, but does not determine
the distribution or account for their dependence.
-/
namespace OMA.S_mo_35928

theorem main : ∀ (x y : ℝ), 0 < x → 0 < y →
    0 < 2*x*y/(x+y) ∧
    2*x*y/(x+y) ≤ (x+y)/2 ∧
    (2*x*y/(x+y) = (x+y)/2 ↔ x=y) := by
  sorry
end OMA.S_mo_35928