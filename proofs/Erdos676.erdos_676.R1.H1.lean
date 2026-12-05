import OMAReductions.R_Erdos676_erdos_676_R1

open Filter

theorem OMA.solution : OMA.R_Erdos676_erdos_676_R1.H1 := by
  rintro ⟨N, h⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 25] with n hn h25
  rw [Erdos676.representation_iff_mod]
  by_cases a : n % 4 < 2
  · exact ⟨2, by decide, by omega, a⟩
  by_cases b : n % 9 < 3
  · exact ⟨3, by decide, by omega, b⟩
  by_cases c : n % 25 < 5
  · exact ⟨5, by decide, h25, c⟩
  obtain ⟨p, hp, _, hs, hr⟩ := h n hn (by omega) (by omega) (by omega)
  exact ⟨p, hp, hs, hr⟩
