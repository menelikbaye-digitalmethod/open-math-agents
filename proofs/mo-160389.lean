import OMAStatements.S_mo_160389

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160389.main) := by
  classical
  intro h
  obtain ⟨k, hk, -⟩ := h (fun _ => 1) (fun _ => Nat.one_pos) rfl ⟨1, by decide⟩
  exact hk ⟨Pi.single 1 k, fun _ => by simp⟩
