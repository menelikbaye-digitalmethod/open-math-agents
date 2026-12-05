import OMAStatements.S_oeis_a067433

open OMA.S_oeis_a067433 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main := by
  intro n hn
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases lt_or_ge n 2 with h | h
  · exact ⟨0, by simp; omega⟩
  by_cases h3 : n % 3 = 0
  · obtain ⟨t, ht⟩ := ih (n / 3) (by omega) (by omega)
    exact ⟨t + 1, by simp [Function.iterate_succ_apply, step, h3, ht]⟩
  · obtain ⟨t, ht⟩ := ih (n / 3 + 1) (by omega) (by omega)
    exact ⟨t + 2, by simp [Function.iterate_succ_apply, step, h3, ht]⟩
