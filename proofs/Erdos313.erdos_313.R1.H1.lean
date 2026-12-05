import OMAReductions.R_Erdos313_erdos_313_R1

-- Step Erdos313.erdos_313.R1.H1: hypothesis H1 of reduction Erdos313.erdos_313.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1.H1 := by
  unfold OMA.R_Erdos313_erdos_313_R1.H1
  intro h
  refine Set.Infinite.of_image Prod.fst ?_
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨P, hN, hpr, heq⟩ := h (B + 2)
  have hmem : (∏ p ∈ P, p, P) ∈ Erdos313.erdos313Solutions := by
    have hne : P.Nonempty := by
      rcases P.eq_empty_or_nonempty with rfl | h'
      · simp at hN
      · exact h'
    refine ⟨by omega, hne, hpr, ?_⟩
    have hpos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by
      exact_mod_cast (hpr p hp).pos
    have hprod : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hpos
    have heqQ : (∑ p ∈ P, ∏ q ∈ P.erase p, (q : ℚ)) + 1 = ∏ p ∈ P, (p : ℚ) := by
      have := congrArg (Nat.cast : ℕ → ℚ) heq
      push_cast at this
      exact this
    have key : ∀ p ∈ P, (1 : ℚ) / p = (∏ q ∈ P.erase p, (q : ℚ)) / ∏ p ∈ P, (p : ℚ) := by
      intro p hp
      rw [← Finset.mul_prod_erase P (fun q => (q : ℚ)) hp]
      have := hpos p hp
      have h2 : (0 : ℚ) < ∏ q ∈ P.erase p, (q : ℚ) :=
        Finset.prod_pos fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      field_simp
    rw [Finset.sum_congr rfl key, ← Finset.sum_div]
    push_cast
    rw [eq_sub_iff_add_eq, ← add_div, heqQ, div_self hprod.ne']
  have := hB ⟨_, hmem, rfl⟩
  simp only at this
  omega
