import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3
-- Credit: @Stewasev
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H1 := by
  have key2 : ∀ x : ℕ, x % 4 = 2 → padicValNat 2 x = 1 := by
    intro x hx
    have hx2 : x = 2 * (x / 2) := by omega
    have hm : ¬ 2 ∣ x / 2 := by omega
    have hm0 : x / 2 ≠ 0 := by omega
    rw [hx2, padicValNat.mul (by norm_num) hm0, padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd hm]
  intro p e hp hp2 hcond
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hsq : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have hev : ∀ k : ℕ, p ^ (2 * k) % 4 = 1 := by
    intro k
    rw [pow_mul, Nat.pow_mod, hsq, one_pow]; norm_num
  have hpowe : p ^ e % 4 = 1 := by
    rcases hcond with he | hp1
    · obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul]
      exact hev k
    · rw [Nat.pow_mod, hp1, one_pow]; norm_num
  have hx : (1 + p ^ e) % 4 = 2 := by omega
  rw [Nat.factorization_def _ Nat.prime_two]
  exact key2 _ hx
