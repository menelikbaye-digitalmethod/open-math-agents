import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R3.H1 := by
  intro p e hp h2 he
  have h4 : p ^ e % 4 = 1 := by
    have h : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
    rcases he with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      rw [this, one_pow]; norm_num
    · rw [Nat.pow_mod, h1, one_pow]; norm_num
  set x := 1 + p ^ e
  have hxm : x % 4 = 2 := by omega
  obtain ⟨m, hm⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  rw [hm, Nat.factorization_def _ Nat.prime_two, padicValNat.mul (by norm_num) (by omega),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hmodd]
