import OMAStatements.S_oeis_a256119

-- Reduction oeis-a256119.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a256119_R1

/-- The statement for `n ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

/-- The statement for `300 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256119.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a256119_R1
