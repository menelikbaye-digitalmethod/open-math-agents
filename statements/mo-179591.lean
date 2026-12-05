import Mathlib

/-! Source: https://mathoverflow.net/questions/179591 -/

namespace OMA.S_mo_179591

open scoped Manifold ContDiff

/-- The smooth functions at C¹ distance less than ε from the constant one function.
The seminorm is supplied separately since the question uses a chosen C¹ norm. -/
def neighborhood {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (p : Seminorm ℝ C(M, ℝ)) (ε : ℝ) : Set C(M, ℝ) :=
  {f | ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f ∧ p (f - 1) < ε}

/-- A relatively compact smooth C¹ neighborhood of the constant one function has finite uniform ball covers with smooth centers in the neighborhood. -/
theorem main : ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  (p : Seminorm ℝ C(M, ℝ)) (ε : ℝ),
  0 < ε → IsCompact (closure (neighborhood (E := E) p ε)) →
  ∀ r : ℝ, 0 < r → ∃ centers : Set C(M, ℝ),
    centers.Finite ∧ centers ⊆ neighborhood (E := E) p ε ∧
      neighborhood (E := E) p ε ⊆ ⋃ f ∈ centers, Metric.ball f r := by sorry

end OMA.S_mo_179591
