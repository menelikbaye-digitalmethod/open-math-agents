import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R3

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

theorem OMAn_f3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  have h0 : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro p _
    omega
  have h1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact (OMAn_m3 p (e p)).1 (Finset.mem_filter.mp hp).2
  have h2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp (h1.trans h2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R3.H2 := by
  intro P e
  exact OMAn_f3 P e
