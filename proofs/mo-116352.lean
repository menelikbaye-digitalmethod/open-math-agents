import OMAStatements.S_mo_116352

open RingTheory.Sequence

theorem OMA.solution : type_of% @OMA.S_mo_116352.main := by
  intro k _ N fs f _ hX
  refine ⟨((isWeaklyRegular_append_iff _ fs [f]).mp hX.toIsWeaklyRegular).1, ?_⟩
  intro h
  apply hX.top_ne_smul
  rw [Ideal.ofList_append]
  apply le_antisymm _ le_top
  calc
    _ = _ := h
    _ ≤ _ := Submodule.smul_mono_left le_sup_left
