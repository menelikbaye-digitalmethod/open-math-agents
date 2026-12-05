import OMAReductions.R_mo_342377_R1

-- Original proof: @ahmeterdempmk. Previous shortening: @vubui.
-- Handle natural subtraction directly and split at c^2 + 3*c.
theorem OMA.solution : OMA.R_mo_342377_R1.H2 := by
  intro a c ha hc h
  have ha' : a - 1 + 1 = a := by omega
  simp [Nat.ascFactorial] at h
  rcases le_or_gt a (c ^ 2 + 3 * c) with h' | h' <;> nlinarith
