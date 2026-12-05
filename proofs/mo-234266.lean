import OMAStatements.S_mo_234266

open OMA.S_mo_234266

private theorem rep_length (w : List ℕ) (r : ℕ) : (rep w r).length = r * w.length := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem OMA.solution : type_of% @OMA.S_mo_234266.main := by
  refine ⟨[0, 1, 0, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1], 2, 2,
    by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  · intro w r h
    have hlen : r * w.length = 10 := by simpa [rep_length] using congrArg List.length h
    by_contra! hshort
    change w.length < 5 at hshort
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hlen : r ≠ 0)
    have hw : w = (rep [0, 1, 0, 1, 0] 2).take w.length := by
      rw [← h]
      simp [rep, List.replicate_succ]
    interval_cases e : w.length <;> try omega
    · have hr : r = 9 := by omega
      subst r
      rw [hw] at h
      exact (by decide : rep [0] 10 ≠ rep [0, 1, 0, 1, 0] 2) h
    · have hr : r = 4 := by omega
      subst r
      rw [hw] at h
      exact (by decide : rep [0, 1] 5 ≠ rep [0, 1, 0, 1, 0] 2) h
  · intro v h
    have hl : 4 = v * 5 := by simpa [rep_length] using congrArg List.length h
    omega
