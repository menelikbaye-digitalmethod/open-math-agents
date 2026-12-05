import OMAStatements.S_mo_284804

theorem OMA.solution : type_of% @OMA.S_mo_284804.main := by
  intro n δ hn hc x c
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime δ n).2 hc
  let z : ZMod n := (c - x) * ↑(u⁻¹)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [ZMod.natCast_zmod_val]
  change x + ((c - x) * ↑(u⁻¹)) * (δ : ZMod n) = c
  rw [← hu]
  simp [mul_assoc]