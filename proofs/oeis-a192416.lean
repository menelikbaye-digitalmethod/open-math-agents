import OMAStatements.S_oeis_a192416

open OMA.S_oeis_a192416

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192416.main) := by
  intro h
  have h₄ : Nat.nth Squarefree 4 = 6 := by
    rw [show 4 = Nat.count Squarefree 6 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have h₅ : Nat.nth Squarefree 5 = 7 := by
    rw [show 5 = Nat.count Squarefree 7 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have h₆ : Nat.nth Squarefree 6 = 10 := by
    rw [show 6 = Nat.count Squarefree 10 by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  have h7 : a 5 = 7 := by
    change Nat.nth Squarefree 5 - Nat.nth Squarefree 5 %
      (Nat.nth Squarefree 5 - Nat.nth Squarefree 4) = 7
    rw [h₅, h₄]
  have h9 : a 6 = 9 := by
    change Nat.nth Squarefree 6 - Nat.nth Squarefree 6 %
      (Nat.nth Squarefree 6 - Nat.nth Squarefree 5) = 9
    rw [h₆, h₅]
  have hc := congrFun h 6
  change a 6 - a 6 % (a 6 - a 5) = a 6 at hc
  rw [h9, h7] at hc
  exact (by decide : ¬ (9 - 9 % (9 - 7) = (9 : ℕ))) hc
