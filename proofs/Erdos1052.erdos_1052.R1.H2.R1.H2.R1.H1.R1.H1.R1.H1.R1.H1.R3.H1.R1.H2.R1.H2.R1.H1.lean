import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1.H2.R1
-- Credit: @cristianuibar
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n
  constructor
  · intro h
    rcases h with ⟨hs, hpos⟩
    exact ⟨hpos, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul ⟨hs, hpos⟩⟩
  · intro h
    obtain ⟨hpos, hprod⟩ := h
    have hsum := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne', hprod] at hsum
    refine ⟨?_, hpos⟩
    omega

