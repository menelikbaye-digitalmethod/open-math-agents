import OMAStatements.S_oeis_a282172

-- Reduction oeis-a282172.R1 of A282172: Pollock tetrahedral numbers conjecture split at n = 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a282172_R1

open OMA.S_oeis_a282172

/-- Finite range: every natural number n <= 300 is a sum of 5 tetrahedral numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

/-- Open tail: every natural number n > 300 is a sum of 5 tetrahedral numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282172.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a282172_R1
