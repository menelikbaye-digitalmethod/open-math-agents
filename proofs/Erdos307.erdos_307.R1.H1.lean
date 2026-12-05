import OMAReductions.R_Erdos307_erdos_307_R1

-- Step Erdos307.erdos_307.R1.H1: hypothesis H1 of reduction Erdos307.erdos_307.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R1.H1 := by
  unfold OMA.R_Erdos307_erdos_307_R1.H1
  rintro ⟨P, Q, _, _, hP, hQ, heq⟩
  refine ⟨P, Q, hP, hQ, ?_⟩
  have key : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (0 : ℚ) < ∏ p ∈ S, (p : ℚ) ∧
      ∑ p ∈ S, (p : ℚ)⁻¹ = (∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℚ)) / ∏ p ∈ S, (p : ℚ) := by
    intro S hS
    have hpos : ∀ p ∈ S, (0 : ℚ) < p := fun p hp => by
      exact_mod_cast (hS p hp).pos
    refine ⟨Finset.prod_pos hpos, ?_⟩
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [← Finset.mul_prod_erase S (fun q => (q : ℚ)) hp]
    have := hpos p hp
    have h2 : (0 : ℚ) < ∏ q ∈ S.erase p, (q : ℚ) :=
      Finset.prod_pos fun q hq => hpos q (Finset.mem_of_mem_erase hq)
    field_simp
  obtain ⟨hPpos, hPs⟩ := key P hP
  obtain ⟨hQpos, hQs⟩ := key Q hQ
  have heqQ := congrArg (Nat.cast : ℕ → ℚ) heq
  push_cast at heqQ
  rw [hPs, hQs, div_mul_div_comm, ← heqQ, div_self (mul_pos hPpos hQpos).ne']
