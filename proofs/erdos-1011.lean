import OMAStatements.S_erdos_1011

open OMA.S_erdos_1011 in
theorem OMA.solution : type_of% @OMA.S_erdos_1011.main :=
  ⟨fun r n => sInf (forcingThresholds r n), fun r n => ⟨Nat.sInf_mem ⟨Nat.card (Sym2 (Fin n)) + 1, fun G h => absurd h (by have := Set.ncard_le_card G.edgeSet; omega)⟩, fun _ => Nat.sInf_le⟩⟩
