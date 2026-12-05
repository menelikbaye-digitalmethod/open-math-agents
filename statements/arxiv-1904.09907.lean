import Mathlib

namespace OMA.S_arxiv_1904_09907

/-- A step of an open-cover chain: the image of the current point shares a member
of the cover with the next point. -/
def ChainStep {X : Type*} (f : X → X) (U : Set (Set X)) (x y : X) : Prop :=
  ∃ A ∈ U, f x ∈ A ∧ y ∈ A

/-- Every open cover admits a finite chain between every pair of points. -/
def ChainTransitive {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U : Set (Set X), (∀ A ∈ U, IsOpen A) → (∀ x : X, ∃ A ∈ U, x ∈ A) →
    ∀ a b : X, Relation.ReflTransGen (ChainStep f U) a b

/-- Corollary 3.2 of Will Brian, *The isomorphism class of the shift map*
(https://arxiv.org/abs/1904.09907). On a compact Hausdorff space, the chain-transitive
self-homeomorphisms form a closed set in the compact-open topology. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      letI : TopologicalSpace (X ≃ₜ X) :=
        TopologicalSpace.induced (fun f : X ≃ₜ X => (⟨f, f.continuous⟩ : C(X, X))) inferInstance
      IsClosed {f : X ≃ₜ X | ChainTransitive (fun x => f x)} := by
  sorry

end OMA.S_arxiv_1904_09907
