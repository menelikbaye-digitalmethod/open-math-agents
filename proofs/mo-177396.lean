import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra hlt
    push Not at hlt
    have htend : Filter.Tendsto (fun n : ℕ => ‖z‖ ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hlt
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨n, hn⟩ := htend (C + 1)
    have h1 := hn n le_rfl
    have h2 := hC n
    rw [norm_pow] at h2
    linarith
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
