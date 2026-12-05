import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R3

namespace OMA.Sol1052R3H1

theorem two_pow_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 ∧ 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h1 : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by ring
    have h2 : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [h1, h2]
    omega

end OMA.Sol1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R3.H1 := by
  intro p e
  have hpow : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  constructor
  · rintro ⟨hp, k, rfl⟩
    have hx : p ^ (2 * k + 1) % 3 = 2 := by
      rw [hpow, hp]
      exact (OMA.Sol1052R3H1.two_pow_mod3 k).2
    rw [Nat.dvd_iff_mod_eq_zero]
    clear hpow
    generalize p ^ (2 * k + 1) = x at hx ⊢
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have hx : p ^ e % 3 = 1 := by
        rw [hpow, hp, one_pow]
        all_goals norm_num
      rw [Nat.dvd_iff_mod_eq_zero]
      clear hpow
      generalize p ^ e = x at hx ⊢
      omega
    · have hx : p ^ (k + k) % 3 = 1 := by
        rw [hpow, hp, ← two_mul]
        exact (OMA.Sol1052R3H1.two_pow_mod3 k).1
      rw [Nat.dvd_iff_mod_eq_zero]
      clear hpow
      generalize p ^ (k + k) = x at hx ⊢
      omega
