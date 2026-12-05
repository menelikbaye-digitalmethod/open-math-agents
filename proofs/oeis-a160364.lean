import OMAStatements.S_oeis_a160364

open OMA.S_oeis_a160364

theorem OMA.solution : type_of% @OMA.S_oeis_a160364.main := by
  intro finiteDrop n
  induction n using (measure (fun i => weight i + cosets i)).wf.induction with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, hz⟩
    · obtain ⟨k, hk⟩ := finiteDrop n (Nat.pos_of_ne_zero hz)
      have smaller : weight (step^[k] n) + cosets (step^[k] n) < weight n + cosets n := by
        rcases hk with ⟨hw, hc⟩ | ⟨hw, hc⟩ <;> omega
      obtain ⟨j, hj⟩ := ih (step^[k] n) smaller
      exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
