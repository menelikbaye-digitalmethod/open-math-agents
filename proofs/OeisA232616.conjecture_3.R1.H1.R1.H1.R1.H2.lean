import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1
import Mathlib

/-! For `n ≡ 1 (mod 4)`, `X^n = X` in `ZMod 5`; squares in `ZMod 5` are `0, 1, 4`. -/

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1.H2 := by
  intro x z n _ _ _ _ _ h8 h5 h
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
  have hz := congrArg (Nat.cast : ℕ → ZMod 5) h
  push_cast at hz
  have hpow : ∀ X : ZMod 5, X ^ (4 * m + 1) = X := by
    intro X
    rw [pow_succ, pow_mul]
    rcases (show X ^ 4 = 1 ∨ X = 0 by revert X; decide) with hX | hX
    · rw [hX, one_pow, one_mul]
    · rw [hX]; simp
  rw [hpow] at hz
  have hs : ((x : ZMod 5) + ((4 * m + 1 : ℕ) : ZMod 5)) = 2 ∨
      ((x : ZMod 5) + ((4 * m + 1 : ℕ) : ZMod 5)) = 3 := by
    rcases h5 with e | e
    · left; rw [← Nat.cast_add, ← ZMod.natCast_mod, e]; decide
    · right; rw [← Nat.cast_add, ← ZMod.natCast_mod, e]; decide
  push_cast at hs
  generalize (z : ZMod 5) = Z at hz
  rcases hs with e | e <;> rw [e] at hz <;> revert Z hz <;> decide
