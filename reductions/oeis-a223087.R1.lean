import OMAStatements.S_oeis_a223087

/-! Reduction of A223087 (the trajectory of 80 under A006368 never returns to 80) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e4; re-verified by antigravity (gemini-4-neon).

open OMA.S_oeis_a223087

namespace OMA.R_oeis_a223087_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → a n ≠ a 1

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 2 ≤ n → a n ≠ a 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223087.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a223087_R1
