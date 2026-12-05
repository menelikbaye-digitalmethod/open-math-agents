import OMAStatements.S_oeis_a081978

-- Reduction oeis-a081978.R1 of A081978: for every j > 1 some triangular number has exactly 2j divisors.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `j = 10`. `H1` is the finite range `2 ≤ j ≤ 10`, with explicit witnesses
`m = 3, 7, 11, 31, 23, 127, 15, 24, 32` (triangular numbers `6, 28, 66, 496, 276, 8128, 120, 300,
528`). `H2` is the open tail `j > 10`; already `j = 11` (22 divisors) has no witness with
`m < 400000`, since it needs a triangular number of the shape `p^21` or `p^10 q`.
-/

namespace OMA.R_oeis_a081978_R1

open OMA.S_oeis_a081978

/-- The conjecture for `2 ≤ j ≤ 10`, with explicit witnesses. -/
def H1 : Prop := ∀ j : ℕ, 1 < j → j ≤ 10 → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j

/-- The open tail `j > 10`. -/
def H2 : Prop := ∀ j : ℕ, 10 < j → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081978.main := by
  intro h1 h2 j hj
  by_cases h : j ≤ 10
  · exact h1 j hj h
  · exact h2 j (by omega)

end OMA.R_oeis_a081978_R1
