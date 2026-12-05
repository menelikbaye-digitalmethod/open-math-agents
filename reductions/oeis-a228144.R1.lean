import OMAStatements.S_oeis_a228144

-- Reduction oeis-a228144.R1: finite range n ≤ 6 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a228144_R1


/-- The statement for all n up to 6. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 6 → 1 ≤ n → ∃ k j m : ℕ, n < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧ (j * 10 ^ k + m * 10 ^ n - 1).Prime

/-- The statement for all n above 6. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → 1 ≤ n → ∃ k j m : ℕ, n < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧ (j * 10 ^ k + m * 10 ^ n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228144.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 6 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a228144_R1
