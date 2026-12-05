import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2.H1 := by
  intro n p j hp hj hdig
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hdig
  rw [pow_succ, Nat.mod_mul]
  have h := Nat.mul_le_mul_left (p ^ i) hdig
  calc p ^ i * p ≤ p ^ i * (2 * (n / p ^ i % p)) := h
    _ = 2 * (p ^ i * (n / p ^ i % p)) := Nat.mul_left_comm _ _ _
    _ ≤ 2 * (n % p ^ i + p ^ i * (n / p ^ i % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
