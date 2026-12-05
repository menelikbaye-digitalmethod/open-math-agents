import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') with m + m = 2 m and the bound
-- b = log_p (2 m) + 1; the index sets Ico 1 (L + 1) and Icc 1 L agree.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1.H1 := by
  intro p m hp
  have hfac : m.centralBinom.factorization p =
      ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter
        fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  rw [hfac]
  apply le_of_eq
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
  constructor
  all_goals
    rintro ⟨⟨ha, hb⟩, hc⟩
    exact ⟨⟨ha, by omega⟩, hc⟩
