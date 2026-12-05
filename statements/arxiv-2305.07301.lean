import Mathlib

/-!
# The commuting graph and maximal abelian subgroups

V. Arvind, Peter J. Cameron, Xuanlong Ma, and Natalia V. Maslova,
*Aspects of the commuting graph*, Proposition 4.5.
https://arxiv.org/abs/2305.07301

The maximal cliques in a finite group's commuting graph are precisely the
carriers of its maximal abelian subgroups. Conversely, two distinct vertices
form an edge exactly when they belong to a common such carrier.
-/

namespace OMA.S_arxiv_2305_07301

def commutingGraph (G : Type) [Group G] : SimpleGraph G where
  Adj a b := a ≠ b ∧ Commute a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def maximalAbelianCarriers (G : Type) [Group G] : Set (Set G) :=
  {S | ∃ H : Subgroup G, Maximal (fun K : Subgroup G => IsMulCommutative K) H ∧
    (H : Set G) = S}

theorem main : ∀ (G : Type) [Group G] [Finite G],
    {S : Set G | Maximal (commutingGraph G).IsClique S} = maximalAbelianCarriers G ∧
    ∀ a b : G, (commutingGraph G).Adj a b ↔
      a ≠ b ∧ ∃ S ∈ maximalAbelianCarriers G, a ∈ S ∧ b ∈ S := by
  sorry

end OMA.S_arxiv_2305_07301
