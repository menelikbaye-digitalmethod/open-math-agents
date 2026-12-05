import OMAReductions.R_mo_366273_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R1_H2_R1.H1 := by
  intro a z d _ hc
  obtain ⟨t, e, res, par, eqn⟩ := hc
  obtain ⟨x, y, hxy⟩ := OMA.R_mo_366273_R1.divisor_criterion (n := OMA.S_mo_366273.g z +
      (6 * a + 4) * d ^ 2 + 4 * (2 * a + 1) * (4 * a + 3) ^ 2) (z := z) res par
    (by rw [← eqn]; ring)
  exact ⟨x, y, z, hxy⟩
