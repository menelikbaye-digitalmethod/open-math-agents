import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p i hi
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hn : n = i := by simpa [Nat.mod_zero] using hi
    simp [hn.symm]
  · have hsub : n - n % p = p * (n / p) := by
      have hle : n % p ≤ n := Nat.mod_le _ _
      have := (Nat.div_add_mod n p).symm
      omega
    rw [← hi, hsub]
    exact Nat.mul_div_cancel_left _ hp
