import OMAStatements.S_mo_108177

theorem OMA.solution : type_of% @OMA.S_mo_108177.main := by
  intro K _ n r s A B
  ext z
  constructor
  · rintro ⟨⟨⟨u, v⟩, huv⟩, hz⟩
    have h : A u - B v = 0 := huv
    change A u = z at hz
    exact ⟨⟨u, hz⟩, ⟨v, (sub_eq_zero.mp h).symm.trans hz⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨(u, v), show A u - B v = 0 from sub_eq_zero.mpr (hu.trans hv.symm)⟩, hu⟩
