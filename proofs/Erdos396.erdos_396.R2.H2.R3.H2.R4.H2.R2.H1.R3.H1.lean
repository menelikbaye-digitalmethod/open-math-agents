import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1.R3.H1
-- Credit: @LK46DPA

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H1 := by
  intro k c K hc hK
  set A := 3 * K * c * (k + 1)
  refine ⟨max (2 * k + 2) A, le_max_left _ _, fun B M hB => ?_⟩
  refine ⟨A ^ 2 * (M + 1) + A + 1, fun T S hT hTS => ?_⟩
  have hB1 : A ≤ B := (le_max_right _ _).trans hB
  have h1 : A * (T / B) ≤ T :=
    (Nat.mul_le_mul_right _ hB1).trans (Nat.mul_div_le T B)
  have h2 : A * Nat.sqrt (M * T) ≤ T := by
    rw [← Nat.mul_self_le_mul_self_iff]
    calc
      (A * Nat.sqrt (M * T)) * (A * Nat.sqrt (M * T))
          = A ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ A ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ = (A ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ (by nlinarith)
  have h3 : A < T := by nlinarith
  have hsum : 3 * (K * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)))) < 3 * T := by
    have heq : 3 * (K * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)))) =
        A * (T / B) + A * Nat.sqrt (M * T) + A := by
      dsimp [A]; ring
    omega
  have hKS : K * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))) < K * S := by omega
  exact Nat.lt_of_mul_lt_mul_left hKS
