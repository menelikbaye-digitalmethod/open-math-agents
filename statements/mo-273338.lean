import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Diameter of a facet of a best-approximating polytope

Source: user3816, MathOverflow question 273338,
https://mathoverflow.net/questions/273338.
Credit: @francescog91

We compare polytopes with exactly the prescribed number of vertices,
in dimensions at least two and with enough vertices for full dimension.
-/

namespace OMA.S_mo_273338

open MeasureTheory
open scoped ENNReal symmDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex polytope with exactly N extreme points. -/
def HasVertices {n : ℕ} (P : Set (E n)) (N : ℕ) : Prop :=
  (∃ s : Finset (E n), P = convexHull ℝ (s : Set (E n))) ∧
    Nat.card (P.extremePoints ℝ) = N

/-- The intersection with a supporting hyperplane has codimension one. -/
def IsFacet {n : ℕ} (P F : Set (E n)) : Prop :=
  ∃ (l : E n →ₗ[ℝ] ℝ) (c : ℝ), l ≠ 0 ∧ (∀ x ∈ P, l x ≤ c) ∧
    F = {x ∈ P | l x = c} ∧ F.Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ F).direction = n - 1

noncomputable def error {n : ℕ} (P : Set (E n)) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : E n) 1 ∆ P)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n N : ℕ), 2 ≤ n → n + 1 ≤ N →
        ∀ P : Set (E n), HasVertices P N →
          (∀ Q : Set (E n), HasVertices Q N → error P ≤ error Q) →
          ∃ F : Set (E n), IsFacet P F ∧
            Metric.diam F ≤ C * (N : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_273338
