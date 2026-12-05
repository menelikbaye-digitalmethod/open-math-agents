import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

-- Step wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1.H1: hypothesis H1 of reduction wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1
-- Credit: @josusanmartin
-- By the handshake lemma twice the number of edges is the degree sum, which is at most twice the number of vertices when every degree is at most 2; the thrackle hypothesis is not needed.

theorem OMA.solution : OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1.H1 := by
  intro V _ G _ hdeg
  classical
  letI := Fintype.ofFinite V
  have h1 : ∀ v, G.degree v ≤ 2 := by
    intro v
    have h := hdeg v
    rw [← _root_.Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at h
    exact h
  have hs := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v, G.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum (fun v _ => h1 v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  omega
