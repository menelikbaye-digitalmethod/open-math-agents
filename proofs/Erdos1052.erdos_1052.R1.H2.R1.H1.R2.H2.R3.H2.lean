import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3

-- Original proof credit is retained in the repository history.
-- Shorter proof: @br4ndyc0ke.

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3.H2 := by
  intro n hn h
  have hu : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    have hs := sum_udiv_eq_prod hn.ne'
    rw [sum_udiv_eq_sum_proper_add hn.ne', h] at hs
    omega
  simpa [Finset.filter_ne', Nat.factorization_def n Nat.prime_two] using
    card_odd_primeFactors_le hu
