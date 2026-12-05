import Mathlib
/-! # Integration of volume forms over manifolds with corners
https://mathoverflow.net/questions/483751 -/
namespace OMA.S_mo_483751
open MeasureTheory Set
open scoped ContDiff
abbrev Q (n : ℕ) := modelWithCornersEuclideanQuadrant n
/-- At most one active boundary coordinate in a corner chart. -/
def low {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M] : Set M :=
  {p | ∃ a : M, p ∈ (chartAt (EuclideanQuadrant n) a).source ∧ ∀ i j : Fin n, extChartAt (Q n) a p i = 0 → extChartAt (Q n) a p j = 0 → i = j}
/-- A volume density is locally absolutely continuous with respect to chart Lebesgue measure. -/
def chartAC {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M] [MeasurableSpace M] (μ : Measure M) :=
  ∀ (a : M) (S : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet S → volume S = 0 → μ ((chartAt (EuclideanQuadrant n) a).source ∩ (extChartAt (Q n) a) ⁻¹' S) = 0

theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M), chartAC (n := n) μ → μ (low (n := n) (M := M))ᶜ = 0 ∧ ∀ f : M → ℝ, ∫ x, f x ∂μ = ∫ x in low (n := n), f x ∂μ := by sorry
end OMA.S_mo_483751
