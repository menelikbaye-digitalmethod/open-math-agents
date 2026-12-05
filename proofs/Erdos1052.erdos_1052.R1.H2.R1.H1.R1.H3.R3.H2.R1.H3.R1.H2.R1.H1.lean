import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R1.H3.R1.H2.R1
-- Credit: @cristianuibar
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro n
  constructor
  · intro h
    obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
    exact ⟨hpos, (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne').symm.trans hs⟩
  · rintro ⟨hpos, hprod⟩
    have hs := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'
    have hadd := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    have hsum :
        ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
      rw [hs, hprod]
    have hproper : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := by
      have h := hsum
      rw [hadd] at h
      omega
    exact ⟨hproper, hpos⟩

