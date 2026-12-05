import OMAStatements.S_oeis_a085887

open OMA.S_oeis_a085887 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085887.main) := fun H => by
  have h : a 8 ≤ 3 := Nat.sInf_le ⟨1, 7, by decide, by decide, rfl, by decide⟩
  have := H.2.2 8 (by decide) (by decide)
  omega
