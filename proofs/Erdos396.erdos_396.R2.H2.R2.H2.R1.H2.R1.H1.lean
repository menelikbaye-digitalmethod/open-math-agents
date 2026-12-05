import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1
-- Credit: @weed1231
-- Write n = i + p * c with i < p; Nat.mod_mul splits n % (p * p ^ j) into n % p + p * (n / p % p ^ j).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i j hip hin hd
  obtain ⟨c, hc⟩ := hd
  have hp : 0 < p := by omega
  have hn : n = i + p * c := by omega
  have hq : n / p = c := by
    rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, zero_add]
  have hr : n % p = i := by
    rw [hn, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hip
  have hc' : (n - i) / p = c := by
    rw [hc, Nat.mul_div_cancel_left _ hp]
  rw [hc', pow_succ', Nat.mod_mul, hr, hq]
  omega
