import OMAStatements.S_mo_365019

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365019.main) := by
  intro bound
  have h := bound 1 (fun _ => 1) (by decide) (fun _ => by decide)
    (fun _ _ _ => Nat.coprime_one_left 1)
  simp [OMA.S_mo_365019.h] at h
