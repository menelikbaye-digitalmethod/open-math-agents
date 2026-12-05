import Mathlib

/-!
# Closed images of linearly ordered spaces
[Source](https://mathoverflow.net/questions/439724)
-/

namespace OMA.S_mo_439724

/-- A topological space `Y` is monotonically normal if there is an operator `H` assigning to each
pair `(A, B)` of disjoint closed subsets an open set `H A B` such that `A ⊆ H A B`,
`Disjoint (closure (H A B)) B`, and `H A B ⊆ H A' B'` whenever `A ⊆ A'` and `B' ⊆ B`. -/
def IsMonotonicallyNormal (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ H : Set Y → Set Y → Set Y,
    (∀ A B, IsClosed A → IsClosed B → Disjoint A B → IsOpen (H A B)) ∧
    (∀ A B, IsClosed A → IsClosed B → Disjoint A B → A ⊆ H A B) ∧
    (∀ A B, IsClosed A → IsClosed B → Disjoint A B → Disjoint (closure (H A B)) B) ∧
    (∀ A B A' B', IsClosed A → IsClosed B → Disjoint A B →
      IsClosed A' → IsClosed B' → Disjoint A' B' →
      A ⊆ A' → B' ⊆ B → H A B ⊆ H A' B')

/-- Every closed continuous surjective image of a linearly ordered topological space is `T1`
and monotonically normal. -/
theorem main :
    ∀ (X Y : Type*) [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
      [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsClosedMap f → Function.Surjective f →
      T1Space Y ∧ IsMonotonicallyNormal Y := by
  sorry

end OMA.S_mo_439724
