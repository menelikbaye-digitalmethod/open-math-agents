import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2

/-! Direct sixth-power algebraic inversion of the pure-cubic norm-1 equation. -/
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H1 := by
  intro A B U V
  dsimp only
  intro h
  have hz : ((A : ℤ) * U ^ 3 - B * V ^ 3) ^ 6 = 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at this
    linear_combination this
  have h1 : |(A : ℤ) * U ^ 3 - B * V ^ 3| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by decide : 6 ≠ 0)).mp (by rw [← abs_pow, hz]; rfl)
  rcases (abs_eq zero_le_one).mp h1 with e | e <;> [right; left] <;> zify <;> linarith
