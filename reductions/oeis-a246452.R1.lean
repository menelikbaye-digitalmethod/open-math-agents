import OMAStatements.S_oeis_a246452

/-! Reduction of A246452 (every m greater than 1 with m^2 + 1 prime is a sum of two such numbers) to the finite range m at most 400 and the open tail m greater than 400. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a246452_R1

open OMA.S_oeis_a246452

/-- The finite range. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 400 → InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

/-- The open tail. -/
def H2 : Prop := ∀ m : ℕ, 400 < m → InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246452.main := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 400 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a246452_R1
