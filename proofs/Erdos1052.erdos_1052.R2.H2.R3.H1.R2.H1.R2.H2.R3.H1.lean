-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2.R3.H1
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H1)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3

-- Shorter proof. Credit: @mhismail3, following @SulkBash's proof of the same dichotomy (Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
      pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩)
    · simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
        ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
