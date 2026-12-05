import OMAStatements.S_oeis_a329126

open OMA.S_oeis_a329126 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329126.main) := fun H => by
  have h : a 3 = 3 := IsLeast.csInf_eq ⟨⟨by decide, fun _ _ => by simp⟩, fun m ⟨hm,hd⟩ =>
    Nat.le_of_dvd hm (by simpa [Nat.ofDigits_digits] using hd 10 (by decide))⟩
  simpa [h] using H 3 (by decide)
