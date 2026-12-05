import Mathlib

/-! Measurability of the union of cut loci along a curve.
Source: https://mathoverflow.net/questions/462863 -/

namespace OMA.S_mo_462863

/-- The metric cut relation: a unit-speed minimizing segment of positive length
that cannot be extended as a minimizing segment. -/
def metricCut {M : Type*} [MetricSpace M] (p q : M) : Prop :=
  ∃ (r : ℝ) (c : ℝ → M), 0 < r ∧ c 0 = p ∧ c r = q ∧
    (∀ u ∈ Set.Icc 0 r, ∀ v ∈ Set.Icc 0 r, dist (c u) (c v) = |u-v|) ∧
    ¬ ∃ (R : ℝ) (d : ℝ → M), r < R ∧
      (∀ u ∈ Set.Icc 0 r, d u = c u) ∧
      (∀ u ∈ Set.Icc 0 R, ∀ v ∈ Set.Icc 0 R, dist (d u) (d v) = |u-v|)

theorem main : ∀ {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (α : ℝ → M) (t : ℝ)
    (T : ℝ → M ≃ᵢ M), Continuous (fun z : ℝ × M => (T z.1).symm z.2) →
    (∀ s, T s (α 0) = α s) → IsClosed {q | metricCut (α 0) q} →
    MeasurableSet {q | ∃ s ∈ Set.Icc 0 t, metricCut (α s) q} := by sorry

end OMA.S_mo_462863
