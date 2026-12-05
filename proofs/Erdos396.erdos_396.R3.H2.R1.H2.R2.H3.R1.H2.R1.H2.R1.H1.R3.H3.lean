import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3
-- Credit: @Whiteoak789
-- H3 := ∀ B k u : ℕ, 1 ≤ k → k + 1 ≤ B → k < B.factorial ^ (k + 1) * (u + 1) - 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro B k u hk hB
  have hF : k + 1 ≤ B.factorial := le_trans hB (Nat.self_le_factorial B)
  have h2 : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 2 * B.factorial ≤ B.factorial ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  omega

