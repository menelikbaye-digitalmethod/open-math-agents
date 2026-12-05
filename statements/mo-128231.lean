import Mathlib

namespace OMA.S_mo_128231

/-- https://mathoverflow.net/questions/128231
A nonexpanding map that shifts a distance-bounding invariant by a constant
preserves distances for pairs where the invariant bound is sharp. This gives a
conditional criterion for connected sum; it does not establish the necessary
knot-invariant hypotheses or settle the general isometry question.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (X : Type*) [PseudoMetricSpace X] (φ : X → X) (I : X → ℝ) (c : ℝ),
    (∀ x y, dist (φ x) (φ y) ≤ dist x y) →
    (∀ x, I (φ x) = I x + c) →
    (∀ x y, |I x - I y| ≤ dist x y) →
    ∀ x y, |I x - I y| = dist x y → dist (φ x) (φ y) = dist x y := by
  sorry

end OMA.S_mo_128231