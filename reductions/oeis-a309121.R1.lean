import OMAStatements.S_oeis_a309121

-- Reduction oeis-a309121.R1 of A309121: split into finite range j <= 200 and open tail j > 200.
-- Credit: @gblacher2

namespace OMA.R_oeis_a309121_R1

/-- Finite-range verification for 1 <= j <= 200. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 200 →
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

/-- Open tail for j > 200. -/
def H2 : Prop :=
  ∀ j : ℕ, 200 < j →
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309121.main := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 200 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a309121_R1
