import OMAStatements.S_oeis_a079629

-- Reduction oeis-a079629.R1: split into the finite range p ≤ 300 and the open tail p > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a079629_R1

/-- Finite range: p ≤ 300. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p + 2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

/-- Open tail: p > 300. -/
def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p + 2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079629.main := by
  intro h1 h2 p hh0 hh1
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h hh0 hh1
  · exact h1 p h hh0 hh1

end OMA.R_oeis_a079629_R1
