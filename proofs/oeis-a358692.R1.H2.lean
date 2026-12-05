import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H2: hypothesis H2 of reduction oeis-a358692.R1

/-! Unfold the Gilbreath table: g 1 0 = 1, g 1 1 = |7 - 3| = 4, so g 2 0 = |4 - 1| = 3. -/

theorem OMA.solution : OMA.R_oeis_a358692_R1.H2 := by
  show OMA.S_oeis_a358692.g 2 0 = 3
  simp [OMA.S_oeis_a358692.g, OMA.S_oeis_a358692.s, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_three_eq_seven]
