import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

namespace OMAEzA6de

theorem carry_iff : ∀ n p j : ℕ, 0 < p →
    (p ^ j ≤ 2 * (n % p ^ j) ↔ 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j) := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have he : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    have := Nat.div_add_mod n (p ^ j)
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [this]
      _ = _ := by ring
  rw [he, Nat.mul_add_div hq]
  constructor
  · intro h
    have : 1 ≤ 2 * (n % p ^ j) / p ^ j := (Nat.le_div_iff_mul_le hq).mpr (by rw [one_mul]; exact h)
    omega
  · intro h
    have h1 : 1 ≤ 2 * (n % p ^ j) / p ^ j := by omega
    have := (Nat.le_div_iff_mul_le hq).mp h1
    rwa [one_mul] at this

theorem carry_le_log : ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) →
    j ≤ Nat.log p (2 * n) := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))

end OMAEzA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H3 := OMAEzA6de.carry_iff
