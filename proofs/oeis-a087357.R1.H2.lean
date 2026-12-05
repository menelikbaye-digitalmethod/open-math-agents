import OMAReductions.R_oeis_a087357_R1

-- Step oeis-a087357.R1.H2: hypothesis H2 of reduction oeis-a087357.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a087357

theorem OMA.solution : OMA.R_oeis_a087357_R1.H2 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp [state] at hm
  | succ n ih =>
    intro m hm
    simp only [state, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact ⟨n, Nat.lt_succ_self n, by rw [h]; rfl⟩
    · obtain ⟨k, hk, hak⟩ := ih m h
      exact ⟨k, Nat.lt_succ_of_lt hk, hak⟩
