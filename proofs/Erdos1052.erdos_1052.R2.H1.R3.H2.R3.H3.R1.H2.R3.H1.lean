import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R3.H1 := by
  have h2pow : ∀ k : ℕ, (2:ℕ)^k % 3 = if k % 2 = 0 then 1 else 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
      rcases Nat.eq_zero_or_pos (n % 2) with h | h
      · rw [if_pos h, if_neg (by omega : ¬ (n + 1) % 2 = 0)]
      · rw [if_neg (by omega : ¬ n % 2 = 0), if_pos (by omega : (n + 1) % 2 = 0)]
  have hmain : ∀ n : ℕ, 3 ∣ 1 + n ↔ n % 3 = 2 := by intro n; omega
  intro p e
  constructor
  · rintro ⟨hp, he⟩
    have ho : e % 2 = 1 := Nat.odd_iff.mp he
    rw [hmain, Nat.pow_mod, hp, h2pow, if_neg (by omega : ¬ e % 2 = 0)]
  · rintro (hp | ⟨hp, he⟩)
    · rw [hmain, Nat.pow_mod, hp, one_pow]
      norm_num
    · have hev : e % 2 = 0 := Nat.even_iff.mp he
      rw [hmain, Nat.pow_mod, hp, h2pow, if_pos hev]
      norm_num
