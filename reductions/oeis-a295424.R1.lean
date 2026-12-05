import OMAStatements.S_oeis_a295424

-- Reduction oeis-a295424.R1: finite range n ≤ 600 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a295424_R1



/-- The statement for all n up to 600. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 600 → Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

/-- The statement for all n above 600. -/
def H2 : Prop := ∀ n : ℕ, 600 < n → Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295424.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a295424_R1
