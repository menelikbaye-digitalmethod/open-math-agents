import OMAStatements.S_mo_419092

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_419092.main := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (ℚ ≃ ℕ))
  refine ⟨ℚ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance, f, ?_,
    univ, univ_nonempty, isClosed_univ, ?_⟩
  · intro U _
    exact (Set.to_countable (f ⁻¹' U)).isGδ_compl
  · intro x _ hx
    rw [continuousWithinAt_univ, ContinuousAt, nhds_discrete ℕ, tendsto_pure] at hx
    obtain ⟨y, hy, heq⟩ := hx.exists_lt
    exact hy.ne (f.injective heq)
