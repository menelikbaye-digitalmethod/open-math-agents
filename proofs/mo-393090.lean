import OMAStatements.S_mo_393090

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf hf0 hax hxb hcases
  rcases hcases with h1 | h2
  · have hmem : x ∈ Set.Icc (a + f 0) (a + f 1) := by
      rw [hf0, add_zero]
      exact ⟨hax, h1.le⟩
    have hcont : ContinuousOn (fun t => a + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    exact ⟨t, ht, Or.inl htx.symm⟩
  · have hmem : x ∈ Set.Icc (b + f 1) (b + f 0) := by
      rw [hf0, add_zero]
      exact ⟨h2.le, hxb⟩
    have hcont : ContinuousOn (fun t => b + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    exact ⟨t, ht, Or.inr htx.symm⟩
