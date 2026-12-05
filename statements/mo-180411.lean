import Mathlib
/-! # The relative h-principle and extension problems
https://mathoverflow.net/questions/180411

The missing exit-to-infinity hypothesis, both on the disk and after placing its boundary in Euclidean space. An exit must at least reach outside every compact set of the ambient manifold.
-/
namespace OMA.S_mo_180411
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (2*n))
def reachesInfinity {X : Type*} [TopologicalSpace X] (C : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ x ∈ C, x ∉ K
theorem main : ∀ n : ℕ, 1 < n →
  IsCompact (Metric.closedBall (0 : E n) 1) ∧
  ∀ B : Set (E n), IsClosed B → Metric.sphere 0 1 ⊆ B → (0 : E n) ∉ B →
    ¬ reachesInfinity (connectedComponentIn Bᶜ 0) := by sorry
end OMA.S_mo_180411
