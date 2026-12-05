import OMAStatements.S_oeis_a400541

-- Reduction oeis-a400541.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a400541_R1

/-- The statement for `n ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y)

/-- The statement for `300 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 2 ≤ n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧ Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y)

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400541.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a400541_R1
