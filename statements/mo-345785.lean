import Mathlib

/-!
# A midpoint ball inside the intersection of two balls

The question asks for a lower bound on the intersection of equal-radius
ℓ₁-balls. In any real normed vector space, two closed balls of radius R whose
centers are at distance d ≤ 2R contain the ball of radius R-d/2 centered at
their midpoint. In particular this applies to ℓ₁; its volume can then give a
lower bound for the intersection volume.

Source: https://mathoverflow.net/questions/345785
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_345785

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ a b : E, ∀ R : ℝ,
    dist a b ≤ 2 * R →
    midpoint ℝ a b ∈ Metric.closedBall a R ∩ Metric.closedBall b R ∧
    Metric.closedBall (midpoint ℝ a b) (R - dist a b / 2) ⊆
      Metric.closedBall a R ∩ Metric.closedBall b R := by sorry

end OMA.S_mo_345785