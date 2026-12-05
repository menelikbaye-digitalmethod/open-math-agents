import OMAReductions.R_oeis_a037069_R1

-- Step oeis-a037069.R1.H2: a least element of a set of naturals is unique:
-- each minimality clause forbids strict inequality in both directions.

theorem OMA.solution : OMA.R_oeis_a037069_R1.H2 := by
  intro n p q hp hq
  obtain ⟨hpp, hpn, hpmin⟩ := hp
  obtain ⟨hqp, hqn, hqmin⟩ := hq
  rcases lt_trichotomy p q with h | h | h
  · exact absurd hpn (hqmin p h hpp)
  · exact h
  · exact absurd hqn (hpmin q h hqp)
