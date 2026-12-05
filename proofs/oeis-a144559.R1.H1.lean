import OMAReductions.R_oeis_a144559_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a144559_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [(1, 1), (1, 3), (1, 4), (1, 5), (1, 6), (4, 3), (4, 5), (4, 6), (5, 3), (5, 5), (5, 6), (5, 7), (5, 8), (7, 3), (7, 6), (11, 6), (11, 11)], _).elim fun x h => ⟨n - Nat.fib x.1 - Nat.fib x.2, x.1, x.2, h.2⟩
  interval_cases n <;> norm_num
