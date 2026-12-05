import Mathlib

/-!
# One Boolean variable with many quadratic constraints

For one 0/1 variable and any collection of quadratic equations, the system
in the question is solvable exactly when all constant terms vanish or all
values at 1 vanish. This gives a complete criterion for that special case.

Source: https://mathoverflow.net/questions/228056
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_228056

theorem main : ∀ (I : Type) (a b c : I → ℤ),
    (∃ x : ℤ, (x = 0 ∨ x = 1) ∧ ∀ i, a i * x^2 + b i * x + c i = 0) ↔
    (∀ i, c i = 0) ∨ (∀ i, a i + b i + c i = 0) := by sorry

end OMA.S_mo_228056