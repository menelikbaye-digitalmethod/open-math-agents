import OMAStatements.S_oeis_a349956

/-! Reduction of A349956 (for m in 5, 65, 85 every m n is m (x^2 + 2 y^2) + z^4 + 4 w^4) to the finite range n at most 150 and the open tail n greater than 150. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a349956_R1

/-- The finite range. -/
def H1 : Prop := ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, n ≤ 150 → ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

/-- The open tail. -/
def H2 : Prop := ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 150 < n → ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349956.main := by
  intro h1 h2 m hm n
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 m hm n h
  · exact h1 m hm n h

end OMA.R_oeis_a349956_R1
