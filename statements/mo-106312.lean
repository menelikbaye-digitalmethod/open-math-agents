import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Strange normal subgroups of profinite groups

Source: https://mathoverflow.net/questions/106312

A profinite group is represented by a compact Hausdorff totally disconnected topological
group. Direct indecomposability of an open subgroup excludes internal direct products of
two nontrivial closed normal subgroups. In a compact Hausdorff group, the multiplication
map of such an internal direct product is a topological isomorphism.
-/

namespace OMA.S_mo_106312

/-- Direct indecomposability as a topological group. -/
def DirectlyIndecomposable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ A B : Subgroup G,
    A.Normal → B.Normal → IsClosed (A : Set G) → IsClosed (B : Set G) →
    Disjoint A B → A ⊔ B = ⊤ →
    (∀ a ∈ A, ∀ b ∈ B, Commute a b) →
    A = ⊥ ∨ B = ⊥

/-- Existence of the dense normal subgroup with all the conditions on the ambient group. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      Infinite G ∧
      ∃ N : Subgroup G, N.Normal ∧ Dense (N : Set G) ∧
        (∀ K : Subgroup G, K.Normal → IsClosed (K : Set G) → K ≤ N → K = ⊥) ∧
        ∀ U : Subgroup G, IsOpen (U : Set G) →
          DirectlyIndecomposable U ∧
          ∀ A : Subgroup U, A.Normal →
            (∀ a ∈ A, ∀ b ∈ A, Commute a b) → A = ⊥ := by
  sorry

end OMA.S_mo_106312
