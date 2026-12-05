import OMAStatements.S_mo_418054

open OMA.S_mo_418054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418054.main) := by
  intro unique
  let C : Cartan PUnit :=
    { gram := fun _ _ ↦ 2
      symmetric := fun _ _ ↦ rfl
      positive := fun _ ↦ by decide
      even_diag := fun _ ↦ dvd_refl _
      off_diag := fun i j h ↦ (h (Subsingleton.elim i j)).elim }
  let vector (a : ℤ) : PUnit ↪ Lattice 1 :=
    ⟨fun _ _ ↦ a, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let sc : Datum C :=
    { rank := 1
      root := vector 2
      coroot := vector 1
      compatible := fun _ _ ↦ by norm_num [C, vector, pairing, Fin.sum_univ_one] <;> rfl }
  let ad : Datum C :=
    { rank := 1
      root := vector 1
      coroot := vector 2
      compatible := fun _ _ ↦ by norm_num [C, vector, pairing, Fin.sum_univ_one] <;> rfl }
  obtain ⟨f, _, hroot, _, _⟩ := unique PUnit C sc ad
  have h : f ((fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ : Fin 1 ↦ (1 : ℤ))) =
      (fun _ : Fin 1 ↦ (1 : ℤ)) := hroot PUnit.unit
  rw [map_add] at h
  have hc := congrFun h (0 : Fin 1)
  simp only [Pi.add_apply] at hc
  omega
