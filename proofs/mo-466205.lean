import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hab' : a ≠ b := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hab' with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  · intro x
    refine ⟨(round x : ℝ), ⟨round x, rfl⟩, ?_⟩
    exact abs_sub_round x
