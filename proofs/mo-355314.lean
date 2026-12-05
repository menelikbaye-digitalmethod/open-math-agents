import OMAStatements.S_mo_355314

open OMA.S_mo_355314 IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_355314.main := by
  intro K _ _ H hzero hstep n _
  have hn (m : ℕ) : Normal K (H m) := by
    induction m with
    | zero =>
      rw [hzero]
      infer_instance
    | succ m ih =>
      apply normal_iff_forall_map_le'.2
      intro σ x hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨U, V, i, j, hUV, hU, hV⟩ := (hstep m y).1 hy
      refine (hstep m _).2 ⟨U, V, i, σ.toAlgHom.comp j, hUV, ?_, ?_⟩
      · change (σ.toAlgHom.comp (j.comp (IntermediateField.inclusion i))).fieldRange = _
        rw [← AlgHom.map_fieldRange, hU]
        exact normal_iff_forall_map_eq'.1 ih σ
      · obtain ⟨z, hz⟩ := hV
        exact ⟨z, congrArg σ hz⟩
  exact isGalois_iff.2 ⟨inferInstance, hn n⟩
