import Mathlib

/-! # Compact Kaehler submanifolds of projectivized Hilbert space
https://mathoverflow.net/questions/321065 -/

open Filter Topology

namespace OMA.S_mo_321065

/-- A projective map is represented by a family of complex lines. In local complex
coordinates it has a nonvanishing holomorphic lift. After rescaling a lift at the
center and shrinking and rescaling its coordinate ball, its norm lies in `[1/2, 2]`
on the unit ball. The image of the smaller ball is still a neighborhood of the
center. The assertion applies in particular to compact Kähler submanifolds; it
needs neither injectivity of the map nor compatibility with a metric on the domain. -/
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [TopologicalSpace M] [CompactSpace M]
    (n : ℕ) (L : M → Submodule ℂ H),
    (∀ x, Module.finrank ℂ (L x) = 1 ∧ FiniteDimensional ℂ (L x)) →
    (∀ x : M, ∃ (p : (Fin n → ℂ) → M) (v : (Fin n → ℂ) → H),
      p 0 = x ∧
      p '' Metric.ball 0 (1/16 : ℝ) ∈ 𝓝 x ∧
      DifferentiableOn ℂ v (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, v z ∈ L (p z) ∧ (1/2 : ℝ) ≤ ‖v z‖ ∧ ‖v z‖ ≤ 2)) →
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ x, L x ≤ V := by sorry

end OMA.S_mo_321065
