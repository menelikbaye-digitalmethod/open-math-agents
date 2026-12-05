import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2
-- Credit: @weed1231
-- Kummer theorem (Mathlib: Nat.factorization_choose') with window length 2n + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p hp
  have hlog : Nat.log p (n + n) < n + n + 1 := by
    have := Nat.log_le_self p (n + n)
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, two_mul]
