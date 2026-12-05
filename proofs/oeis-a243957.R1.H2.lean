import OMAReductions.R_oeis_a243957_R1

theorem OMA.solution : OMA.R_oeis_a243957_R1.H2 := by
  intro n _ _ hres _
  unfold OMA.S_oeis_a243957.f at hres
  have hsq := Nat.pow_mod n 2 3
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with h | h | h <;> rw [h] at hsq <;> omega
