import OMAStatements.S_oeis_a108393

-- Reduction oeis-a108393.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a108393_R1

/-- The statement for `p ≤ 500` (finite range, checked case by case). -/
def H1 : Prop := ∀ p : ℕ, p ≤ 500 → p.Prime → p ∉ ({23, 83, 113, 811} : Finset ℕ) → ∃ k : ℕ, 1 ≤ k ∧ (p ^ 2 + k ^ 2).Prime ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2

/-- The statement for `500 < p` (the open tail). -/
def H2 : Prop := ∀ p : ℕ, 500 < p → p.Prime → p ∉ ({23, 83, 113, 811} : Finset ℕ) → ∃ k : ℕ, 1 ≤ k ∧ (p ^ 2 + k ^ 2).Prime ∧ p ^ 2 + k ^ 2 < (p + 1) ^ 2

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108393.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 500 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a108393_R1
