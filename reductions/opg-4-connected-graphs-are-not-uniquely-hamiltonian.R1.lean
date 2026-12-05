import OMAStatements.S_opg_4_connected_graphs_are_not_uniquely_hamiltonian

/-!
# A second Hamiltonian cycle: split off graphs with two universal vertices

H1 is the case where `G` has two distinct vertices `u, w` adjacent to every other vertex.
Then swapping `u` and `w` in a Hamiltonian cycle `H` gives another Hamiltonian cycle `K` of `G`
(every new edge is at `u` or `w`), and `K ≠ H`: otherwise the transposition would be an
automorphism of the `n`-cycle, `n ≥ 5`, fixing `n - 2` vertices, which forces either a triangle
or two vertices with the same two neighbours, impossible in `C_n`.
H2 is the remaining case: no two distinct vertices are both universal.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1

open SimpleGraph

/-- `G` has two distinct universal vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    ∀ H : SimpleGraph V, H ≤ G →
      Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      ∃ K : SimpleGraph V, K ≤ G ∧
        Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

/-- The remaining case: no two distinct universal vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 < Fintype.card V →
    (∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
    (¬ ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)) →
    ∀ H : SimpleGraph V, H ≤ G →
      Nonempty (H ≃g cycleGraph (Fintype.card V)) →
      ∃ K : SimpleGraph V, K ≤ G ∧
        Nonempty (K ≃g cycleGraph (Fintype.card V)) ∧ K ≠ H

theorem main : H1 → H2 → type_of% @OMA.S_opg_4_connected_graphs_are_not_uniquely_hamiltonian.main := by
  intro h1 h2 V _ G hn hc
  by_cases h : ∃ u w : V, u ≠ w ∧ (∀ x, x ≠ u → G.Adj u x) ∧ (∀ x, x ≠ w → G.Adj w x)
  · exact h1 V G hn hc h
  · exact h2 V G hn hc h

end OMA.R_opg_4_connected_graphs_are_not_uniquely_hamiltonian_R1
