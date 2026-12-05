import Mathlib

/-!
# Exterior limits of countable sets in pseudoradial spaces

Alan Dow and István Juhász, *On the cardinality of separable pseudoradial
spaces*, Proposition 3.6.
https://arxiv.org/abs/2012.02751

In a regular pseudoradial space, each point in the closure of a countable
set A outside A is in the closure of the new limits of ordinary sequences
in A. The exterior limit point is the one used in the proposition's proof.
-/

namespace OMA.S_arxiv_2012_02751

open Filter
open scoped Topology

def RadiallyClosed {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (κ : Cardinal.{u}), κ ≤ Cardinal.mk X →
    ∀ [Nonempty κ.ord.ToType] (f : κ.ord.ToType → X) (x : X),
      (∀ i, f i ∈ A) → Tendsto f atTop (𝓝 x) → x ∈ A

def Pseudoradial (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, RadiallyClosed A → IsClosed A

theorem main : ∀ (X : Type*) [TopologicalSpace X] [T3Space X],
    Pseudoradial X → ∀ (A : Set X), A.Countable → ∀ z ∈ closure A \ A,
      z ∈ closure (seqClosure A \ A) := by
  sorry

end OMA.S_arxiv_2012_02751
