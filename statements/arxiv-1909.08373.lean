import Mathlib

/-!
# The Infinite Lucchesi-Younger Conjecture

Source: https://arxiv.org/abs/1909.08373
Credit: Sudharsan Rajendiran

arXiv:1909.08373 (On the Infinite Lucchesi-Younger Conjecture I) considers extending the theorem of
Lucchesi and Younger to infinite digraphs, restricting attention to finite dicuts. A finitary dijoin of
a weakly connected digraph `D` is an edge set meeting every non-empty finite dicut of `D`. An optimal
pair for `D` is a pair `(F, 𝓑)` where `𝓑` is a set of disjoint finite dicuts, `F` is a finitary
dijoin, `F ⊆ ⋃ 𝓑`, and `|F ∩ B| = 1` for every `B ∈ 𝓑`. Conjecture 1.3 of the paper (the Infinite
Lucchesi-Younger Conjecture): every weakly connected digraph admits an optimal pair.

Conventions: as in the paper, digraphs may have parallel edges but no loops. A digraph is given by a
vertex type `V`, an edge type `E` and maps `tail head : E → V` with `tail e ≠ head e`; no finiteness or
countability is assumed. Weakly connected means the underlying simple graph (adjacency: distinct
vertices joined by some edge in either direction) is connected. A dicut is an edge set of the form
`{e | tail e ∈ X ∧ head e ∉ X}` for some `X ⊆ V` such that no edge has its tail outside `X` and its
head in `X` (a cut all of whose edges are directed to a common side). Disjointness of `𝓑` is pairwise
disjointness of distinct members.
-/

namespace OMA.S_arxiv_1909_08373

/-- `B` is a dicut of the digraph `(tail, head)`. -/
def IsDicut {V E : Type} (tail head : E → V) (B : Set E) : Prop :=
  ∃ X : Set V, B = {e | tail e ∈ X ∧ head e ∉ X} ∧ ∀ e, ¬ (tail e ∉ X ∧ head e ∈ X)

/-- The underlying simple graph of the digraph `(tail, head)`. -/
def underlying {V E : Type} (tail head : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, tail e = u ∧ head e = v

/-- `F` is a finitary dijoin: it meets every non-empty finite dicut. -/
def IsFinitaryDijoin {V E : Type} (tail head : E → V) (F : Set E) : Prop :=
  ∀ B : Set E, IsDicut tail head B → B.Finite → B.Nonempty → (F ∩ B).Nonempty

/-- `(F, 𝓑)` is an optimal pair. -/
def IsOptimalPair {V E : Type} (tail head : E → V) (F : Set E) (𝓑 : Set (Set E)) : Prop :=
  (∀ B ∈ 𝓑, IsDicut tail head B ∧ B.Finite) ∧ 𝓑.PairwiseDisjoint id ∧
    IsFinitaryDijoin tail head F ∧ F ⊆ ⋃₀ 𝓑 ∧ ∀ B ∈ 𝓑, (F ∩ B).ncard = 1

theorem main :
    ∀ (V E : Type) (tail head : E → V), (∀ e, tail e ≠ head e) →
      (underlying tail head).Connected →
        ∃ (F : Set E) (𝓑 : Set (Set E)), IsOptimalPair tail head F 𝓑 := by
  sorry

end OMA.S_arxiv_1909_08373
