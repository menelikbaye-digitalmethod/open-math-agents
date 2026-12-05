import Mathlib

/-! # Topology for bounded operators quotiented by Schatten ideal
https://mathoverflow.net/questions/177620 -/
namespace OMA.S_mo_177620
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Ops (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def rankAtMost (n : ℕ) : Set (Ops H) := {A | Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ (n : Cardinal)}

/-- Approximation-number characterization of Schatten membership on a Hilbert space. -/
def Schatten (p : ℝ) (A : Ops H) : Prop := Summable fun n : ℕ => Metric.infDist A (rankAtMost n) ^ p

/-- The quotient topology is locally convex and its defining seminorm is precisely
operator-norm distance to finite-rank operators (the essential norm). -/
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (p : ℝ), 2 ≤ p → ∀ (S : Submodule ℂ (Ops H)), (∀ A, A ∈ S ↔ Schatten p A) → LocallyConvexSpace ℝ (Ops H ⧸ S) ∧ ∀ A : Ops H, ‖S.mkQ A‖ = Metric.infDist A (⋃ n, rankAtMost n) := by sorry
end OMA.S_mo_177620
