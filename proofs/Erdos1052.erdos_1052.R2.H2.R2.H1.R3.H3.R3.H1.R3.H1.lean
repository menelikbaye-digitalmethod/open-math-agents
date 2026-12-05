import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R3

theorem OMAn_m3 (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  have h1 : p % 3 = 1 → (p ^ e) % 3 = 1 := by
    intro h
    rw [Nat.pow_mod, h]
    simp
  have h2e : p % 3 = 2 → Even e → (p ^ e) % 3 = 1 := by
    rintro h ⟨k, rfl⟩
    rw [← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod p 2, h]
    norm_num
  have h2o : p % 3 = 2 → Odd e → (p ^ e) % 3 = 2 := by
    rintro h ⟨k, rfl⟩
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p 2, h]
    norm_num
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have h3 := h2o hh.1 hh.2
    omega
  · rcases hh with h | ⟨h, he⟩
    · have h3 := h1 h
      omega
    · have h3 := h2e h he
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R3.H1 := by
  intro p e
  exact OMAn_m3 p e
