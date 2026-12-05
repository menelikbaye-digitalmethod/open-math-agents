import OMAReductions.R_Erdos545_erdos_545_R1

-- Step Erdos545.erdos_545.R1.H1: hypothesis H1 of reduction Erdos545.erdos_545.R1
-- Credit: @ehsanmok

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos545_erdos_545_R1.H1 := by
  classical
  intro m V _ G _ hdeg hedge
  let e := Fintype.equivFin V
  let G' := G.map e.toEmbedding
  let f : G ≃g G' := SimpleGraph.Iso.map e G
  refine ⟨_, G', ?_, ?_, ?_, ?_⟩
  · calc
      Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = 2 * G.edgeSet.ncard := by
        rw [G.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset,
          Set.ncard_coe_finset]
      _ = 2 * m := by rw [hedge]
  · intro x
    have h := hdeg (e.symm x)
    rw [← f.degree_eq (e.symm x)] at h
    convert h
    exact (e.apply_symm_apply x).symm
  · rw [← hedge, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr f.mapEdgeSet.symm
  · unfold diagonalGraphRamsey graphRamsey
    congr 1
    ext n
    refine forall_congr' fun C => ?_
    rw [isContained_congr_left f, isContained_congr_left f]
