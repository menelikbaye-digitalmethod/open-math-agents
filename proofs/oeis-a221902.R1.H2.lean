import OMAReductions.R_oeis_a221902_R1

theorem OMA.solution : OMA.R_oeis_a221902_R1.H2 := by
  intro n _ _ _ h
  unfold OMA.S_oeis_a221902.f at h
  have hs := Nat.pow_mod n 2 3
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r : n % 3 <;> omega
