import Mathlib

/-! John Collum, MathOverflow 151101, “Maximizing an integral over a convex region”,
https://mathoverflow.net/questions/151101. The question requests a tighter
upper bound, not a closed formula for the optimizer. Yoav Kallus's comment suggests a
Lagrange multiplier; completing its square and integrating on the inner
half-sized copy of the region gives the improvement below. The positive
parts handle arbitrary real coefficients; for positive coefficients and the
outer radius R this strictly improves the stated a + b R. -/
namespace OMA.S_mo_151101
open MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ (C : Set Plane), IsCompact C → Convex ℝ C → 0 ∈ C →
    volume C = 1 → ∀ (R : ℝ), 0 ≤ R → (∀ x ∈ C, ‖x‖ ≤ R) →
    ∀ (a b : ℝ) (f : Plane → ℝ), (∀ᵐ x ∂volume.restrict C, 0 ≤ f x) →
    IntegrableOn f C → (∫ x in C, f x) = 1 →
    (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤
      max a 0 + max b 0 * R - max a 0 * (max b 0 * R) / (8 * (max a 0 + max b 0 * R)) := by
  sorry
end OMA.S_mo_151101
