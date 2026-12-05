import FormalConjectures.ErdosProblems.«1008»

-- The original maximal-forest proof is by @Genbox (#25).
-- This version builds on @jacklarmer's shortening.

open SimpleGraph

theorem OMA.solution : type_of% @Erdos1008.erdos_1008.variants.lower_bound := by
  classical
  refine ⟨1 / 2, by norm_num, fun V _ G => ?_⟩
  obtain ⟨F, _, hF⟩ := G.exists_maximal_isAcyclic_of_le_isAcyclic bot_le isAcyclic_bot
  refine ⟨F, hF.1.1, isAcyclic_iff_free_cycleGraph.1 hF.1.2 4 (by decide), ?_⟩
  have h : G.edgeFinset.card ≤ (2 * F.edgeFinset.card) ^ 2 := by
    rw [← G.card_edgeFinset_induce_of_support_subset fun v hv => by
      obtain ⟨w, hw⟩ := G.mem_support.1 hv
      exact mem_support_of_reachable hw.ne (G.reachable_eq_of_maximal_isAcyclic F hF ▸ hw.reachable)]
    refine ((G.induce F.support).card_edgeFinset_le_card_choose_two.trans
      (Nat.choose_le_pow _ _)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← F.sum_degrees_support_eq_twice_card_edges, ← Set.toFinset_card F.support]
    simpa using Finset.card_nsmul_le_sum _ _ (1 : ℕ) fun v hv =>
      (F.degree_pos_iff_mem_support v).2 (Set.mem_toFinset.1 hv)
  simp_rw [← Real.sqrt_eq_rpow, Set.ncard_eq_toFinset_card']
  have : √(G.edgeSet.toFinset.card : ℝ) ≤ 2 * F.edgeSet.toFinset.card := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast h⟩
  linarith
