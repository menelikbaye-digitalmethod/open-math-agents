import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3

/-!
Credit: @shawnveltman. This reduction separates the three remaining orders
61 through 63 from the two critical-core cases at order 64. The order-64
leaves have separately checked proofs; this reduction assumes them explicitly.
Core extraction and the free-set bounds reuse the public parent helpers,
retaining its credits to @SanskarX10, @Exten298, @divmxnd0x, @tameraktasTU,
@FelixDou, and the other contributors credited there.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1

/-- The unrestricted H(n)=13 assertion at orders 61, 62, and 63. -/
def H1 : Prop :=
  ∀ n, 61 ≤ n → n < 64 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- A critical core at order 64 cannot have every active vertex nonfull. -/
def H2 : Prop :=
  let Good (Q : SimpleGraph (Fin 64)) (c : Sym2 (Fin 64) → Bool) : Prop :=
    ∀ t : Finset (Fin 64), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ G C : SimpleGraph (Fin 64), G.CliqueFree 4 → C ≤ G →
    (∀ U : Finset (Fin 64),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12) →
    (∀ v, G.degree v ≤ 12) →
    (∃ u v, C.Adj u v) →
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
    (¬ ∃ c, Good C c) →
    (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) →
    (∀ v, 0 < C.degree v → G.degree v < 12) → False

/-- A critical core at order 64 cannot contain an active full vertex. -/
def H3 : Prop :=
  let Good (Q : SimpleGraph (Fin 64)) (c : Sym2 (Fin 64) → Bool) : Prop :=
    ∀ t : Finset (Fin 64), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ G C : SimpleGraph (Fin 64), G.CliqueFree 4 → C ≤ G →
    (∀ U : Finset (Fin 64),
      (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12) →
    (∀ v, G.degree v ≤ 12) →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
    (¬ ∃ c, Good C c) →
    (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) →
    ∀ v, G.degree v = 12 → 0 < C.degree v → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3.H3 := by
  classical
  intro hsmall hnonfull hfull n hn61 hn65 hH G hG
  by_cases hn64 : n < 64
  · exact hsmall n hn61 hn64 hH G hG
  have hn : n = 64 := by omega
  subst n
  by_cases hdeg : ∀ v, G.degree v ≤ 12
  · let Good (Q : SimpleGraph (Fin 64)) (c : Sym2 (Fin 64) → Bool) : Prop :=
      ∀ t : Finset (Fin 64), Q.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
    by_cases hcol : ∃ c, Good G c
    · obtain ⟨c,hc⟩ := hcol
      exact Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc
    by_cases hfree : ∃ U : Finset (Fin 64),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 13 ≤ U.card
    · obtain ⟨U,hU,hcard⟩ := hfree
      simpa [hH] using
        Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hcard hU
    have hno : ∀ U : Finset (Fin 64),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12 := by
      intro U hU
      by_contra! hcard
      exact hfree ⟨U,hU,hcard⟩
    obtain ⟨C,hCG,hCedge,_,_,hCdens,hCdeg,hCbad,hCdel⟩ :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
        Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G hG hcol
    exfalso
    by_cases hall : ∀ v, 0 < C.degree v → G.degree v < 12
    · exact hnonfull G C hG hCG hno hdeg hCedge hCdens hCdeg hCbad hCdel hall
    · push Not at hall
      obtain ⟨v,hvpos,hvfull⟩ := hall
      have hv12 : G.degree v = 12 := by have := hdeg v; omega
      exact hfull G C hG hCG hno hdeg hCdeg hCbad hCdel v hv12 hvpos
  · push Not at hdeg
    obtain ⟨v,hv⟩ := hdeg
    have hcard : 13 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    simpa [hH] using
      Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G
        (G.neighborFinset v) hcard
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset
          (fun u hu => (G.mem_neighborFinset v u).mp hu))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1
