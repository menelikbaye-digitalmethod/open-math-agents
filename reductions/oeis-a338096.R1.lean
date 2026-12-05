import OMAStatements.S_oeis_a338096

-- Reduction oeis-a338096.R1: finite range n ≤ 200 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a338096_R1



/-- The statement for all n up to 200. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → ∃ x y z w k : ℕ, 1 ≤ k ∧ x + 2 * y + 3 * z = 2 ^ k ∧ 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

/-- The statement for all n above 200. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ x y z w k : ℕ, 1 ≤ k ∧ x + 2 * y + 3 * z = 2 ^ k ∧ 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338096.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a338096_R1
