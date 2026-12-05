import OMAStatements.S_oeis_a230040

-- Reduction oeis-a230040.R1: finite range n ≤ 150 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a230040_R1

open OMA.S_oeis_a230040

/-- The statement for all n up to 150. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 150 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

/-- The statement for all n above 150. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230040.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a230040_R1
