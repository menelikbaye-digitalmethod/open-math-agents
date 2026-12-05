import OMAStatements.S_oeis_a270920

/-! Reduction of A270920 (every positive n is a positive triangular number plus a positive square plus a fifth power of absolute value at most n) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a270920_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < n → ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270920.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a270920_R1
