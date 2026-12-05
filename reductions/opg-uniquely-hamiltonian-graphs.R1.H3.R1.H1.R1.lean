import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1

-- Reduction opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1.R1 of step opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1
-- Credit: @John-A-McMahon
-- H1 is Thomason's edge-parity (lollipop) lemma (1978): if every even-degree vertex lies on one
-- edge e of a Hamilton cycle c, there is a second Hamilton cycle. It is the same statement as
-- step opg-uniquely-hamiltonian-graphs.R1.H1.
-- H2 is the residual finite check: 4-regular graphs of order at most 21 with a Hamilton cycle c
-- for which NO spanning subgraph K containing c has all its even-degree vertices on one edge of c.
-- (For 4-regular G, G - E(c) is a 2-factor F; such a K exists e.g. whenever F has at most one odd
-- cycle, or exactly two odd cycles joined by an edge of c, via K = c plus a near-perfect matching
-- of F. So H2 only concerns graphs whose complementary 2-factor has many odd cycles.)

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
      ∀ (e : Sym2 V), e ∈ c.edges →
        (∀ u, G.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 21 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        (¬ ∃ (K : SimpleGraph V) (decK : DecidableRel K.Adj),
            letI := decK
            K ≤ G ∧ (∀ e, e ∈ c.edges → e ∈ K.edgeSet) ∧
              ∃ e, e ∈ c.edges ∧ ∀ u, K.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1.H1 := by
  intro parity rest V _ _ G _ hcard hreg v c hc
  by_cases hK : ∃ (K : SimpleGraph V) (decK : DecidableRel K.Adj),
      letI := decK
      K ≤ G ∧ (∀ e, e ∈ c.edges → e ∈ K.edgeSet) ∧
        ∃ e, e ∈ c.edges ∧ ∀ u, K.degree u % 2 ≠ 1 → u ∈ e
  · obtain ⟨K, decK, hKG, hcK, e, he, hdeg⟩ := hK
    letI := decK
    let cK : K.Walk v v := c.transfer K hcK
    have hcK' : IsHamiltonCycle K cK := by
      refine ⟨hc.1.transfer hcK, ?_⟩
      intro w
      simp only [cK, Walk.support_transfer]
      exact hc.2 w
    have heK : e ∈ cK.edges := by
      simp only [cK, Walk.edges_transfer]
      exact he
    obtain ⟨w, d, hd, hne⟩ := parity V K v cK hcK' e heK hdeg
    refine ⟨w, d.mapLe hKG, ⟨(Walk.isCycle_mapLe hKG).2 hd.1, ?_⟩, ?_⟩
    · simpa only [Walk.support_mapLe_eq_support] using hd.2
    · simpa only [Walk.edges_mapLe_eq_edges, cK, Walk.edges_transfer] using hne
  · exact rest V G hcard hreg v c hc hK

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1
