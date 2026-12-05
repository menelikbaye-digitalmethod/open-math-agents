import OMAStatements.S_oeis_a343950

-- Reduction oeis-a343950.R1: split into the finite range n ≤ 150 and the open tail n > 150.
-- Credit: @gblacher2

namespace OMA.R_oeis_a343950_R1

/-- Finite range: n ≤ 150. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 7 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2)

/-- Open tail: n > 150. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 7 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343950.main := by
  intro h1 h2 n hh0
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hh0
  · exact h1 n h hh0

end OMA.R_oeis_a343950_R1
