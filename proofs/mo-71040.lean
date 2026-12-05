import OMAStatements.S_mo_71040

theorem OMA.solution : type_of% @OMA.S_mo_71040.main := by
  intro X Y _ _ _ _ _ _ f φ
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ Y).surjective φ
  ext x
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (f.adjoint_inner_left x y).symm
