import OMAReductions.R_oeis_a068494_R1

-- The remainder stays even because both the dividend and its totient are even.
theorem OMA.solution : OMA.R_oeis_a068494_R1.H1 := by
  intro n hn he hr
  have h := Nat.mod_mod_of_dvd n (even_iff_two_dvd.mp (Nat.totient_even hn))
  simp [hr, Nat.even_iff.mp he] at h
