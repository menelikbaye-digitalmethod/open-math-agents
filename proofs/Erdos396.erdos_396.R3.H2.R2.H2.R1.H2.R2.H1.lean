import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2
-- Credit: @weed1231
-- Kummer theorem (Mathlib: Nat.factorization_choose') with window length log_p (2n) + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := Nat.log p (n + n) + 1) (by omega)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul, Nat.lt_succ_iff]
