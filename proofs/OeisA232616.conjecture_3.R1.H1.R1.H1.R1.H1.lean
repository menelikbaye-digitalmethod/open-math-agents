import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1
import Mathlib

/-! For odd `n`, `X^n = X` in `ZMod 3`; squares in `ZMod 3` are `0, 1`. -/

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1.H1 := by
  intro x z n _ _ _ hn2 _ _ h3 h
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hz := congrArg (Nat.cast : ℕ → ZMod 3) h
  push_cast at hz
  have hpow : ∀ X : ZMod 3, X ^ (2 * m + 1) = X := by
    intro X
    rw [pow_succ, pow_mul]
    rcases (show X ^ 2 = 1 ∨ X = 0 by revert X; decide) with hX | hX
    · rw [hX, one_pow, one_mul]
    · rw [hX]; simp
  rw [hpow] at hz
  have hs : ((x : ZMod 3) + ((2 * m + 1 : ℕ) : ZMod 3)) = 2 := by
    rw [← Nat.cast_add, ← ZMod.natCast_mod, h3]; decide
  push_cast at hs
  rw [hs] at hz
  generalize (z : ZMod 3) = Z at hz
  revert Z
  decide
