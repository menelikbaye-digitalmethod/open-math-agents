import Mathlib

namespace OMA.S_mo_511722

open MeasureTheory

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def normalizedRestriction {n : ℕ}
    (H : Measure (Euclidean n)) (E : Set (Euclidean n)) : Measure (Euclidean n) :=
  (H E)⁻¹ • H.restrict E

/-- MathOverflow 511722 (https://mathoverflow.net/questions/511722/).
An integrally dimensional Hausdorff-measurable set of positive finite
measure has a positive-measure rectifiable component if the sum of two
independent points drawn from its normalized Hausdorff measure returns
to the set with positive probability. -/
theorem main :
    ∀ k n : ℕ, 0 < k → k < n →
    ∀ E : Set (Euclidean n),
      let H : Measure (Euclidean n) := Measure.hausdorffMeasure (k : ℝ)
      let μ := normalizedRestriction H E
      NullMeasurableSet E H → 0 < H E → H E < ⊤ →
      0 < ((μ.prod μ).map (fun p : Euclidean n × Euclidean n => p.1 + p.2)) E →
      ∃ f : ℕ → Euclidean k → Euclidean n,
        (∀ i, ∃ L : NNReal, LipschitzWith L (f i)) ∧
        0 < H (E ∩ ⋃ i, Set.range (f i)) := by
  sorry

end OMA.S_mo_511722
