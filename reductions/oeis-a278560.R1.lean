import OMAStatements.S_oeis_a278560

/-! Reduction of A278560 (every n is a square plus a sum of three squares x^2 + y^2 + z^2 with x + 3y + 5z a square) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

open OMA.S_oeis_a278560

namespace OMA.R_oeis_a278560_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278560.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a278560_R1
