import OMAStatements.S_mo_26856

theorem OMA.solution : type_of% @OMA.S_mo_26856.main :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, m, hm⟩ =>
    Module.mem_support_iff_exists_annihilator.2
      ⟨m, fun _ hr => hm ▸ Ideal.le_radical (Submodule.mem_colon_singleton.2
        ((Submodule.mem_annihilator_span_singleton _ _).1 hr))⟩
