import Mathlib
/-! # A univalent function with nonnegative coefficients
The Möbius function z/(1-z) is injective on the open unit disk and has Taylor
series z+z²+⋯ there. Its coefficients are nonnegative and it has a pole at 1,
providing an explicit example from the class discussed in the question.
Source: https://mathoverflow.net/questions/129138
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_129138
theorem main :
  (∀ z : ℂ, ‖z‖ < 1 → (∑' n : ℕ, z^(n+1)) = z/(1-z)) ∧
  (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → z/(1-z)=w/(1-w) → z=w) := by sorry
end OMA.S_mo_129138