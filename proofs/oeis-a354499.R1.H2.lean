import OMAReductions.R_oeis_a354499_R1

-- Step oeis-a354499.R1.H2: hypothesis H2 of reduction oeis-a354499.R1

/-! (2k+1)^2 + 652 is prime for k = 0..17 (norm_num) and 37^2 + 652 = 2021 = 43 * 47, so the least non-prime index is 18. -/

theorem OMA.solution : OMA.R_oeis_a354499_R1.H2 := by
  show OMA.S_oeis_a354499.a 326 = 18
  unfold OMA.S_oeis_a354499.a
  have h18 : (18 : ℕ) ∈ {k : ℕ | ¬ ((2 * k + 1) ^ 2 + 2 * 326).Prime} := by
    show ¬ ((2 * 18 + 1) ^ 2 + 2 * 326).Prime
    norm_num
  apply le_antisymm (Nat.sInf_le h18)
  apply le_csInf ⟨18, h18⟩
  intro k hk
  by_contra hlt
  push Not at hlt
  simp only [Set.mem_setOf_eq] at hk
  interval_cases k <;> norm_num at hk
