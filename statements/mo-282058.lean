import Mathlib

namespace OMA.S_mo_282058

/-- The Ellis semigroup of an action of a group `T` on a topological space `X`: the closure in
`X → X` (equipped with the topology of pointwise convergence) of the set of transition maps
`fun x => t • x` for `t : T`. -/
def EllisSemigroup (X T : Type) [TopologicalSpace X] [Group T] [MulAction T X] : Set (X → X) :=
  closure {f : X → X | ∃ t : T, f = fun x => t • x}

/-- A left ideal of `E ⊆ (X → X)` (under function composition) is a nonempty subset `I ⊆ E`
closed under left composition by elements of `E`. -/
def IsLeftIdeal {X : Type} (E I : Set (X → X)) : Prop :=
  I.Nonempty ∧ I ⊆ E ∧ ∀ f ∈ E, ∀ g ∈ I, f ∘ g ∈ I

/-- A minimal left ideal of `E` is a left ideal of `E` that contains no proper left ideal of `E`. -/
def IsMinimalLeftIdeal {X : Type} (E I : Set (X → X)) : Prop :=
  IsLeftIdeal E I ∧ ∀ J : Set (X → X), IsLeftIdeal E J → J ⊆ I → J = I

/-- Two elements `u, v : X → X` are equivalent idempotents if both are idempotent under
composition and satisfy `u ∘ v = v` and `v ∘ u = u`. -/
def EquivIdempotents {X : Type} (u v : X → X) : Prop :=
  u ∘ u = u ∧ v ∘ v = v ∧ u ∘ v = v ∧ v ∘ u = u

/-- MathOverflow #282058 (Equivalent Idempotents in the Ellis Semigroup):
Let `(X, T)` be a dynamical system where an infinite group `T` acts continuously and faithfully
on a compact Hausdorff space `X`, and let `E(X)` be its Ellis semigroup. Suppose `E(X)` has
exactly three minimal left ideals `I₁, I₂, I₃`, and `u ∈ I₁`, `v ∈ I₂`, `w ∈ I₃` are three
distinct pairwise equivalent idempotents. Must there exist `x ∈ X` such that `u x`, `v x`, and
`w x` are pairwise distinct? -/
theorem main :
    ∀ (X T : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [Group T] [Infinite T] [MulAction T X] [ContinuousConstSMul T X] [FaithfulSMul T X]
      (I₁ I₂ I₃ : Set (X → X)) (u v w : X → X),
      IsMinimalLeftIdeal (EllisSemigroup X T) I₁ →
      IsMinimalLeftIdeal (EllisSemigroup X T) I₂ →
      IsMinimalLeftIdeal (EllisSemigroup X T) I₃ →
      I₁ ≠ I₂ → I₂ ≠ I₃ → I₁ ≠ I₃ →
      (∀ I : Set (X → X), IsMinimalLeftIdeal (EllisSemigroup X T) I →
        I = I₁ ∨ I = I₂ ∨ I = I₃) →
      u ∈ I₁ → v ∈ I₂ → w ∈ I₃ →
      u ≠ v → v ≠ w → u ≠ w →
      EquivIdempotents u v → EquivIdempotents v w → EquivIdempotents u w →
      ∃ x : X, u x ≠ v x ∧ v x ≠ w x ∧ u x ≠ w x := by
  sorry

end OMA.S_mo_282058
