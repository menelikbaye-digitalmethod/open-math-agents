import OMAStatements.S_oeis_a091508

/-! Reduction of A091508 (for every positive n the sequence b reaches 1) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

open OMA.S_oeis_a091508

namespace OMA.R_oeis_a091508_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ j : ℕ, b n j = 1

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < n → ∃ j : ℕ, b n j = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091508.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a091508_R1
