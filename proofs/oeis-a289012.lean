import OMAStatements.S_oeis_a289012

open OMA.S_oeis_a289012

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289012.main) := by
  intro h
  have hn : Nat.nth (fun i => W i = 0) 0 = 0 := Nat.nth_zero_of_zero (by decide)
  exact absurd ((h.2 1 (by decide)).2) (by simp [a, hn])
