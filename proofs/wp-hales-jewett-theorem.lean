import OMAStatements.S_wp_hales_jewett_theorem

theorem OMA.solution : type_of% @OMA.S_wp_hales_jewett_theorem.main := by
  intro n
  obtain ⟨ι, ιfin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin n) Bool
  refine ⟨Fintype.card ι, fun C => ?_⟩
  obtain ⟨l, c, cl⟩ := hι fun v => C (v ∘ (Fintype.equivFin ι).symm)
  refine ⟨⟨l.idxFun ∘ (Fintype.equivFin ι).symm, ?_⟩, c, cl⟩
  obtain ⟨i, hi⟩ := l.proper
  exact ⟨Fintype.equivFin ι i, by simpa using hi⟩
