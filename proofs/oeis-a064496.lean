import OMAStatements.S_oeis_a064496

theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun k hk => ?_⟩, by norm_num, ?_⟩
  · obtain ⟨h1, h2⟩ := hk
    omega
  · intro p hp h8 hleast
    obtain ⟨_, h7⟩ := hleast.1
    obtain ⟨t, rfl⟩ : ∃ t, p = 24 * t + 17 := ⟨p / 24, by omega⟩
    refine ⟨7 * t + 5, 42 * t + 30, (24 * t + 17) * (42 * t + 30), by omega, by omega,
      by positivity, ?_⟩
    push_cast
    field_simp
    ring
