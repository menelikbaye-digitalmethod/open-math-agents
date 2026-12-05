import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R3
import Mathlib.Data.ZMod.Basic

-- Shorter proof (the first solve keeps its credit). Credit: @neebs12

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R3.H1 := by
  intro p e
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [← ZMod.natCast_mod p 3]
  constructor
  · rintro ⟨hp, he⟩
    rw [hp, show ((2 : ℕ) : ZMod 3) = -1 by decide, he.neg_pow, one_pow]
    simp
  · rintro (hp | ⟨hp, he⟩)
    · rw [hp, Nat.cast_one, one_pow]
      decide
    · rw [hp, show ((2 : ℕ) : ZMod 3) = -1 by decide, he.neg_pow, one_pow]
      decide
