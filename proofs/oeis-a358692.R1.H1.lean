import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H1: hypothesis H1 of reduction oeis-a358692.R1

/-! Unfold the Gilbreath table: g 1 0 = |p(2) - 2| = |3 - 2| = 1 (Nat.nth_prime_one_eq_three). -/

theorem OMA.solution : OMA.R_oeis_a358692_R1.H1 := by
  show OMA.S_oeis_a358692.g 1 0 = 1
  simp [OMA.S_oeis_a358692.g, OMA.S_oeis_a358692.s, Nat.nth_prime_one_eq_three]
