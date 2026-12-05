import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4
-- Credit: @uchiha-asha
-- H1 := ∀ n p j : ℕ, 0 < p → 2 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ^ 2 ≤ 2 * n

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H1 := by
  intro n p j hp hj h
  by_contra! hc
  simp [Nat.div_eq_of_lt (hc.trans_le (Nat.pow_le_pow_right hp hj))] at h
