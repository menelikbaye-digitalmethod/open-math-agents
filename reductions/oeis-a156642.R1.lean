import OMAStatements.S_oeis_a156642

-- Reduction oeis-a156642.R1: finite range n ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a156642_R1



/-- The statement for all n up to 300. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2

/-- The statement for all n above 300. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a156642.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a156642_R1
