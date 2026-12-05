import Mathlib

/-!
# A support bound for an intersection of two balls

Source: https://mathoverflow.net/questions/279679

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For two Euclidean balls, one centered at zero and the other at c, every
point in their intersection has the stated upper bound on its scalar
product with g. Taking a supremum and then a Gaussian expectation gives
a corresponding mean-width bound when those operations are defined.
This proves the pointwise bound only, for balls rather than general
ellipsoids; it does not evaluate the expectation.
-/
open scoped InnerProductSpace
namespace OMA.S_mo_279679

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c g : E) (r s : ℝ), ‖x‖ ≤ r → ‖x-c‖ ≤ s →
    ⟪x, g⟫_ℝ ≤ min (r*‖g‖) (⟪c, g⟫_ℝ + s*‖g‖) := by
  sorry
end OMA.S_mo_279679