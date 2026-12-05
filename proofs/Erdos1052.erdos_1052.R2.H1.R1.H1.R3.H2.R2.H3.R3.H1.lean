import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R3

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H1.lean of this repository (Apache 2.0), adapted to this identical step.

-- Shorter proof. Credit: @mhismail3, following @SulkBash's proof of the same dichotomy (Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R3.H1 := by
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
