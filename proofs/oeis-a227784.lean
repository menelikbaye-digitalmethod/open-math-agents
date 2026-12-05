import OMAStatements.S_oeis_a227784

open OMA.S_oeis_a227784 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227784.main) := fun H => by
  have h : a 41 ≤ 1 := Nat.sInf_le ⟨fun _ => 3, by decide⟩
  have e := (H 41 (by decide)).1 (by decide)
  omega
