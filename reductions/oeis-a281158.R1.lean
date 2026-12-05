import OMAStatements.S_oeis_a281158

-- Reduction oeis-a281158.R1: finite range n ≤ 200 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a281158_R1

open OMA.S_oeis_a281158

/-- The statement for all n up to 200. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

/-- The statement for all n above 200. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281158.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a281158_R1
