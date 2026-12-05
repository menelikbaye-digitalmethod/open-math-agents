import Mathlib

/-!
# Two questions about subsequential spaces with countable k-network

Source: https://mathoverflow.net/questions/292129

A space is subsequential if it is homeomorphic to a subspace of a sequential space. A family `𝒩`
of subsets of a space `X` is a k-network if for every open `U ⊆ X` and every compact `K ⊆ U` there
is a finite `ℱ ⊆ 𝒩` with `K ⊆ ⋃ ℱ ⊆ U`. By the asker's answer to an earlier post, the smallest
class of spaces that contains every `ℝ^n` and is closed under subspaces and quotients consists of
the subspaces of sequential spaces of cardinality at most `𝔠` with a countable k-network.

Question 1 of the post: is every subsequential space with a countable k-network a subspace of a
sequential space with a countable k-network? `main` states yes. The asker expects the answer no
and suggests two possible counterexamples: the countable subsequential space of Franklin and
Rajagopalan of subsequential order `ω_1`, and the countable power of the Fréchet-Urysohn fan
(Question 2 asks whether the latter is subsequential). A disproof is a subsequential space with a
countable k-network that embeds into no sequential space with a countable k-network.

Formalization: no separation axiom is assumed, as in the post. Sequential is Mathlib's
`SequentialSpace`, compact is `IsCompact`, and subspaces are given by embeddings
(`Topology.IsEmbedding`). Spaces range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_292129

def IsKNetwork {X : Type} [TopologicalSpace X] (N : Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ K : Set X, IsCompact K → K ⊆ U →
    ∃ F : Set (Set X), F.Finite ∧ F ⊆ N ∧ K ⊆ ⋃₀ F ∧ ⋃₀ F ⊆ U

def HasCountableKNetwork (X : Type) [TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧ IsKNetwork N

def IsSubsequential (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), SequentialSpace Y ∧ ∃ f : X → Y, Topology.IsEmbedding f

theorem main : ∀ (X : Type) [TopologicalSpace X], IsSubsequential X → HasCountableKNetwork X →
    ∃ (Z : Type) (_ : TopologicalSpace Z), SequentialSpace Z ∧ HasCountableKNetwork Z ∧
      ∃ f : X → Z, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_292129
