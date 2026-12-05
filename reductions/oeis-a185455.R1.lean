import OMAStatements.S_oeis_a185455

-- Reduction oeis-a185455.R1: finite range up to 1000000000000 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a185455_R1

open OMA.S_oeis_a185455

/-- Finite range (M ≤ 1000000000000). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 1000000000000 → ∃ j : ℕ, M < f^[j] 7

/-- Open tail (beyond 1000000000000). -/
def H2 : Prop :=
  ∀ M : ℕ, 1000000000000 < M → ∃ j : ℕ, M < f^[j] 7

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185455.main := by
  intro h1 h2 M
  rcases Nat.lt_or_ge 1000000000000 M with h | h
  · exact h2 M h
  · exact h1 M h

end OMA.R_oeis_a185455_R1
