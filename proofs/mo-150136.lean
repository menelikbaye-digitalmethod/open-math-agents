import OMAStatements.S_mo_150136

open FirstOrder FirstOrder.Language Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_150136.main := by
  constructor
  · intro L M _ _
    constructor
    · intro hc N _ _ hcard he
      letI : N ⊨ L.completeTheory M := he.theory_model
      exact hc (Theory.ModelType.of _ M) (Theory.ModelType.of _ N) rfl hcard
    · intro h A B hA hB
      have eA : M ≅[L] A := elementarilyEquivalent_iff.mpr
        (fun φ => (realize_iff_of_model_completeTheory M A φ).symm)
      have eB : M ≅[L] B := elementarilyEquivalent_iff.mpr
        (fun φ => (realize_iff_of_model_completeTheory M B φ).symm)
      obtain ⟨a⟩ := h A hA eA
      obtain ⟨b⟩ := h B hB eB
      exact ⟨b.comp a.symm⟩
  · intro M N _ _ _ _ hm hn hM he
    letI : N ⊨ Language.order.dlo := he.theory_model_iff.mp hM
    exact aleph0_categorical_dlo
      (Theory.ModelType.of _ M) (Theory.ModelType.of _ N) hm (hn.trans hm)
