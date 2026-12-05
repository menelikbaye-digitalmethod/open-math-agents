import OMAStatements.S_oeis_a240130

-- Reduction oeis-a240130.R1: finite range up to 500 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a240130_R1

/-- Finite range (0 <= p <= 500). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 500 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

/-- Open tail (beyond 500). -/
def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240130.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge 500 p with h | h
  · exact h2 p h hp
  · exact h1 p hp h

end OMA.R_oeis_a240130_R1
