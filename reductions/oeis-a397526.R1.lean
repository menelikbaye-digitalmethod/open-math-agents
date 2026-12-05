import OMAStatements.S_oeis_a397526

-- Reduction oeis-a397526.R1: finite range n ≤ 200 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a397526_R1



/-- The statement for all n up to 200. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 0 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n = p + q ∧ (2 * p + 1).Prime ∧ (4 * q + 1).Prime

/-- The statement for all n above 200. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 0 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n = p + q ∧ (2 * p + 1).Prime ∧ (4 * q + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397526.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a397526_R1
