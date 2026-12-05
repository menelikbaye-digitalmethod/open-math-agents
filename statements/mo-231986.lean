import Mathlib

/-!
# Positive volume for the image of an argmax selector

Source: https://mathoverflow.net/questions/231986
Credit: @marcusbuffett
-/

namespace OMA.S_mo_231986

open scoped BigOperators

open MeasureTheory Metric Set

/-- The image of each positive-radius ball under the maximizing selector has
positive Lebesgue measure if the constraint set contains a neighborhood of zero
and the objective has supporting supergradients continuous and zero there at
the origin. The selector is specified only on the open unit ball. -/
theorem main : ∀ (n : ℕ),
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (Ω : Set E) (φ : E → ℝ) (s G : E → E),
    IsCompact Ω → (∃ L : NNReal, LipschitzOnWith L φ Ω) →
    (∀ ξ ∈ ball 0 1, s ξ ∈ Ω ∧
      ∀ y ∈ Ω, φ y - ‖y - ξ‖ ^ 2 / 2 ≤ φ (s ξ) - ‖s ξ - ξ‖ ^ 2 / 2) →
    (∃ ρ : ℝ, 0 < ρ ∧ ball (0 : E) ρ ⊆ Ω) →
    ContinuousAt G 0 → G 0 = 0 →
    (∀ x ∈ Ω, ∀ y ∈ Ω, φ y ≤ φ x + inner ℝ (y - x) (G x)) →
    ∀ r : ℝ, 0 < r → 0 < volume (s '' ball 0 (min r 1)) := by
  sorry

end OMA.S_mo_231986
