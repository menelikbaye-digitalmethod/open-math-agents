import Mathlib

/-!
# Collectionwise Hausdorffness of normal manifolds

Rudin's conjecture as discussed in Mathieu Baillif's MathOverflow question
https://mathoverflow.net/questions/251509/is-there-a-normal-non-collectionwise-hausdorff-manifold.

A manifold here is connected, Hausdorff and locally Euclidean of a fixed
finite dimension. The charted space assumption expresses local Euclideanness.
-/

namespace OMA.S_mo_251509

universe u

def CollectionwiseHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → DiscreteTopology D →
    ∃ U : D → Set X,
      (∀ x, IsOpen (U x) ∧ U x ∩ D = {x.val}) ∧
      Pairwise (fun x y => Disjoint (U x) (U y))

theorem main : ∀ (n : ℕ) (X : Type u) [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [NormalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
    CollectionwiseHausdorff X := by
  sorry

end OMA.S_mo_251509
