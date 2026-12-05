import OMAStatements.S_oeis_a090530

-- Reduction oeis-a090530.R1: split into the finite range p ≤ 300 and the open tail p > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a090530_R1

/-- Finite range: p ≤ 300. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

/-- Open tail: p > 300. -/
def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090530.main := by
  intro h1 h2 p hh0
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h hh0
  · exact h1 p h hh0

end OMA.R_oeis_a090530_R1
