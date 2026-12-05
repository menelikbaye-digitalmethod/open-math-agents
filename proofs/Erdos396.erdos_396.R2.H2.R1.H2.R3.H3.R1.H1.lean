import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R1
-- Credit: @weed1231
-- Write n = p * c + i with i < p; then n / p = c and n / p ^ (r + 1) = n / p / p ^ r.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro n p i r hip hin hd
  obtain ⟨c, hc⟩ := hd
  have hp : 0 < p := by omega
  have hn : n = i + p * c := by omega
  have hq : n / p = c := by
    rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, zero_add]
  have hc' : (n - i) / p = c := by
    rw [hc, Nat.mul_div_cancel_left _ hp]
  rw [hc', pow_succ', ← Nat.div_div_eq_div_mul, hq]
