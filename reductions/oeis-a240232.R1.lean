import OMAStatements.S_oeis_a240232

-- Reduction oeis-a240232.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a240232_R1

/-- The statement for `p ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ p : ℕ, p ≤ 300 → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The statement for `300 < p` (the open tail). -/
def H2 : Prop := ∀ p : ℕ, 300 < p → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240232.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge 300 p with h | h
  · exact h2 p h
  · exact h1 p h

end OMA.R_oeis_a240232_R1
