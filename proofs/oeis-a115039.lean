import OMAStatements.S_oeis_a115039

-- Problem: A115039: x^2 + p is a perfect power for every prime p.
-- For p = 2: 5^2 + 2 = 3^3. For odd p = 2k + 1: k^2 + (2k + 1) = (k + 1)^2.

theorem OMA.solution : type_of% @OMA.S_oeis_a115039.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · exact ⟨5, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨k, k + 1, 2, le_rfl, by ring⟩
