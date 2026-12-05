import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n p hp hn
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj.1).1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd := hj.2
  rw [Nat.add_sub_cancel] at hd
  have hmod : n % p ^ (i + 1) = n % p ^ i + p ^ i * (n / p ^ i % p) := by
    first
    | exact Nat.mod_pow_succ
    | exact Nat.mod_pow_succ n i
    | (rw [pow_succ]; exact Nat.mod_mul)
    | (rw [pow_succ, Nat.mod_mul])
  rw [hmod, pow_succ]
  have hmul := Nat.mul_le_mul_left (p ^ i) hd
  nlinarith [hmul, Nat.zero_le (n % p ^ i)]
