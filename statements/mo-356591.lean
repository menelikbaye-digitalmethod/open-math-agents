import Mathlib

/-! # Packing a Riemannian manifold with disjoints balls
https://mathoverflow.net/questions/356591 -/

open MeasureTheory Metric Set Filter
open scoped Topology

namespace OMA.S_mo_356591

/-- The local ball-volume form of the Riemannian hypotheses: the volume ratios
are bounded by a single constant at arbitrarily small positive scales at each
point. For Riemannian volume one may take any constant larger than `3 ^ dim M`,
by the small-ball volume asymptotic. No uniform small scale is required. -/
theorem main : ∀ {M : Type*} [MetricSpace M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsLocallyFiniteMeasure μ]
    (C : NNReal),
    (∀ x : M, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ (C : ENNReal) * μ (closedBall x r)) →
    ∃ t : Set (M × ℝ), t.Countable ∧
      (∀ p ∈ t, 0 < p.2 ∧ IsCompact (closedBall p.1 p.2)) ∧
      t.PairwiseDisjoint (fun p ↦ closedBall p.1 p.2) ∧
      μ (univ \ ⋃ p ∈ t, closedBall p.1 p.2) = 0 := by sorry

end OMA.S_mo_356591
