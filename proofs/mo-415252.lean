import OMAStatements.S_mo_415252

/-!
Proof of `mo-415252`: the tail event `{u ∈ [0, 1] | t ≤ min u (1 - u)}` for
`0 ≤ t ≤ 1/2` equals the interval `[t, 1 - t]`, which has Lebesgue measure `1 - 2t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415252.main := by
  intro t ht _ht'
  have hset :
      {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ min u (1 - u)} = Set.Icc t (1 - t) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨_, htu, htu1⟩
      exact ⟨htu, by linarith⟩
    · rintro ⟨htu, hut⟩
      exact ⟨⟨by linarith, by linarith⟩, htu, by linarith⟩
  rw [hset, Real.volume_Icc]
  congr 1
  ring
