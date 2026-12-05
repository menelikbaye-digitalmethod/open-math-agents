import OMAStatements.S_oeis_a055188

open OMA.S_oeis_a055188

private theorem written_positive (n : ℕ) : ∀ x ∈ written n, 0 < x := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    intro x hx
    rw [written, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · simp only [nextSegment, List.mem_flatMap, List.mem_eraseDups] at hx
      obtain ⟨y, hy, hx⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.count_pos_iff.mpr hy
      · exact ih _ hy

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055188.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  exact (Nat.lt_irrefl 0) (written_positive n 0 hn)
