import OMAStatements.S_oeis_a022552

-- Reduction oeis-a022552.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a022552_R1

/-- The statement for `n ≤ 500` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 500 → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2

/-- The statement for `500 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a022552.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a022552_R1
