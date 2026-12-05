import OMAStatements.S_oeis_a090688

/-! Reduction of A090688 (every k at least 1, other than a square greater than 2, makes k x^2 - 1 prime for some x at least 1) to the finite range k at most 400 and the open tail k greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a090688_R1

/-- The finite range. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 400 → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 400 < k → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090688.main := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 400 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a090688_R1
