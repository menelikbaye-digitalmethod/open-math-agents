import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm f
  obtain ⟨S, hS, b, hb⟩ := hm (fun e => f (e.map (Fin.castLEEmb hmn)))
  refine ⟨S.map (Fin.castLEEmb hmn), by rw [Finset.card_map, hS], b, ?_⟩
  intro e he he3
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
  rw [Finset.card_map] at he3
  exact hb u hu he3
