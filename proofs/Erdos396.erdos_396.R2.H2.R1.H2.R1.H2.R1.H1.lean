import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- Write n = p * c + i with i < p; then n / p = c and n / p ^ (r + 1) = n / p / p ^ r.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i r hi hin ⟨c, hc⟩
  have hp : 0 < p := by omega
  have hn : n = i + p * c := by omega
  nth_rw 1 [hn]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hi, zero_add, hc, Nat.mul_div_cancel_left _ hp]
