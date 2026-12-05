import OMAStatements.S_oeis_a210650

/-! Reduction of A210650 (for n above 1 some k between 0 and n makes one of (2^k - 1) 2^n - 1, (2^k - 1) 2^n + 1, (2^k + 1) 2^n - 1, (2^k + 1) 2^n + 1 prime) to the finite range n at most 23 and the open tail n greater than 23. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a210650_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 23 → 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 23 < n → 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (((2 ^ k - 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k - 1) * 2 ^ n + 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n - 1).Prime ∨ ((2 ^ k + 1) * 2 ^ n + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210650.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 23 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a210650_R1
