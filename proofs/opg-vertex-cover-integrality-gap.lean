import OMAStatements.S_opg_vertex_cover_integrality_gap

open OMA.S_opg_vertex_cover_integrality_gap

-- Take G = H = the empty graph: Duplicator copies Spoiler (diagonal positions), and vc of the empty graph is 0.
theorem OMA.solution : type_of% @OMA.S_opg_vertex_cover_integrality_gap.main :=
  fun _ _ => ⟨1, one_pos, 0, fun _ _ => ⟨⊥, ⊥,
    ⟨{p | ∀ i a b, p i = some (a, b) → a = b}, by simp, by grind [PartialIso],
      fun _ _ _ => ⟨.refl _, by grind [Function.update]⟩⟩,
    by simp [vc, Nat.sInf_eq_zero.2]⟩⟩
