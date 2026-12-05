import OMAStatements.S_oeis_a115041

theorem OMA.solution : type_of% @OMA.S_oeis_a115041.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨k,hk⟩
  · exact ⟨5,3,3,by decide,by decide⟩
  · exact ⟨k,k+1,2,by decide,by rw [hk]; ring⟩