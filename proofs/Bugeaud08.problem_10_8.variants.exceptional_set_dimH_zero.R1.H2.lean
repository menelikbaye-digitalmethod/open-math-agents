import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1

/-! A positive lower limit gives a positive eventual threshold. -/

open Filter Set

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1.H2 := by
  intro p _ ξ h
  let u (q : ℕ) := q * (padicNorm p q : ℝ) * distToNearestInt (q * ξ)
  have b : ∀ᶠ q in atTop, 0 ≤ u q := .of_forall fun q => by
    have := padicNorm.nonneg (p := p) (q : ℚ)
    unfold u distToNearestInt
    positivity
  have c := not_not.1 (h ∘ Real.sSup_of_not_bddAbove)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (le_liminf_of_le c b) h.symm)
  exact mem_iUnion.2 ⟨k, eventually_atTop.1 ((eventually_lt_of_lt_liminf hk ⟨0, b⟩).mono fun _ e => e.le)⟩
