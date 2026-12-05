import OMAStatements.S_oeis_a109874

open OMA.S_oeis_a109874 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109874.main) := fun H => by
  have h : 2 ≤ a 4 := Nat.le_findGreatest (by decide +kernel) (by decide +kernel)
  have e := H.2.1 4 2 (by decide) rfl
  omega
