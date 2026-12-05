import OMAStatements.S_oeis_a390118

-- Reduction oeis-a390118.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a390118_R1

/-- The statement for `n ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2

/-- The statement for `300 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 1 < n → ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390118.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a390118_R1
