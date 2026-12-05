import Mathlib

/-!
# A question on Hilbert geometries as metric-measure spaces

Source: https://mathoverflow.net/questions/164812

Use open metric balls and the ambient-dimensional Hausdorff measure of the
Hilbert metric. The source's midpoint is the metric midpoint on the Euclidean
line segment, as clarified by the author in the comments.
-/

namespace OMA.S_mo_164812

open MeasureTheory Set

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- On the interior of a convex body, Hilbert distance is given by the cross ratio
of the two points and the ordered boundary endpoints of their chord. -/
def IsHilbertMetric {n : ℕ} (K : Set (Point n))
    (hilbertMetric : MetricSpace ↥(interior K)) : Prop :=
  letI : MetricSpace ↥(interior K) := hilbertMetric
  ∀ x y : ↥(interior K), x ≠ y →
    ∃ a ∈ frontier K, ∃ b ∈ frontier K,
      (x : Point n) ∈ openSegment ℝ a (y : Point n) ∧
      (y : Point n) ∈ openSegment ℝ (x : Point n) b ∧
      dist x y = (1 / 2 : ℝ) * Real.log
        ((dist (x : Point n) b / dist (y : Point n) b) *
         (dist (y : Point n) a / dist (x : Point n) a))

/-- Two open balls of equal positive finite Hausdorff measure in a Hilbert geometry
have a set of chord midpoints of at most that measure. -/
theorem main :
    ∀ (n : ℕ) (K : Set (Point n)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ hilbertMetric : MetricSpace ↥(interior K), IsHilbertMetric K hilbertMetric →
    letI : MetricSpace ↥(interior K) := hilbertMetric
    letI : MeasurableSpace ↥(interior K) := borel ↥(interior K)
    letI : BorelSpace ↥(interior K) := ⟨rfl⟩
    ∀ (c₁ c₂ : ↥(interior K)) (r₁ r₂ : ℝ) (ν : ENNReal),
      0 < ν → ν < ⊤ →
      let B₁ := Metric.ball c₁ r₁
      let B₂ := Metric.ball c₂ r₂
      let μ : Measure ↥(interior K) := Measure.hausdorffMeasure (n : ℝ)
      μ B₁ = ν → μ B₂ = ν →
      μ {z | ∃ x ∈ B₁, ∃ y ∈ B₂,
        (z : Point n) ∈ segment ℝ (x : Point n) (y : Point n) ∧
        dist x z = dist z y} ≤ ν := by
  sorry

end OMA.S_mo_164812
