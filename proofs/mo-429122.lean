import OMAStatements.S_mo_429122

theorem OMA.solution : type_of% @OMA.S_mo_429122.main := by
  intro f hsurj hpos
  exact ⟨(strictMono_of_deriv_pos hpos).injective, hsurj⟩
