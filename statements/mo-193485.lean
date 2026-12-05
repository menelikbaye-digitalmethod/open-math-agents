import Mathlib

/-!
# Covering the one-dimensional hypercube
The question asks for the number of radius-r balls needed to cover hypercube
vertices. In dimension one, for 0 < r < 1/2, no single open ball covers both
vertices 0 and 1, while two balls suffice.

Source: https://mathoverflow.net/questions/193485
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_193485

theorem main : (∀ c r : ℝ, r < 1/2 → ¬ (|0-c| < r ∧ |1-c| < r)) ∧
    (∀ r : ℝ, 0 < r → ∃ c₀ c₁ : ℝ, |0-c₀| < r ∧ |1-c₁| < r) := by sorry

end OMA.S_mo_193485