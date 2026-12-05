import OMAStatements.S_mo_98958

theorem OMA.solution : type_of% @OMA.S_mo_98958.main := by
  classical
  intro n _ H hH
  obtain ⟨h, hn⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH
  apply Matrix.det_zero_of_row_eq (i := 0) (j := (h : ZMod n))
    (fun e => hn (Subtype.ext e.symm))
  funext x
  simp [sub_eq_add_neg, H.add_mem_cancel_right (H.neg_mem h.property)]
