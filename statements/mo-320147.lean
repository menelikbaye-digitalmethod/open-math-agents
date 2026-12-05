import Mathlib

/-!
# Is the Baireness a 3-space property of topological groups

Source: https://mathoverflow.net/questions/320147 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a space is countably cellular if it does not contain an uncountable family of
pairwise disjoint open sets. Problem: let `H` be a closed normal subgroup of a topological
group `G`, and `G/H` be the quotient topological group. Assume that the spaces `H` and `G/H`
are Baire and one of them is countably cellular. Is the space `G` Baire?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A topological group is Mathlib's `IsTopologicalGroup`, with no separation axiom assumed,
  as none is stated in the source.
* `H` carries the subspace topology and `G ⧸ H` the quotient topology.
* The members of a family of pairwise disjoint open sets are taken nonempty. This changes
  nothing: a set of pairwise disjoint sets contains the empty set at most once.
-/

namespace OMA.S_mo_320147

universe u

/-- `X` is countably cellular: every family of pairwise disjoint nonempty open subsets of `X`
is countable. -/
def CountablyCellular (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H : Subgroup G) [H.Normal],
      IsClosed (H : Set G) → BaireSpace H → BaireSpace (G ⧸ H) →
      (CountablyCellular H ∨ CountablyCellular (G ⧸ H)) → BaireSpace G := by
  sorry

end OMA.S_mo_320147
