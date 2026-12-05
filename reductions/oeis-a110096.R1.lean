import OMAStatements.S_oeis_a110096

-- Reduction oeis-a110096.R1 of A110096: for every n ≥ 1 some k > 0 makes k + 2^1, ..., k + 2^n all prime (a(n) > 0).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `8`. `H1` is the finite range, with least witnesses `k = 1, 1, 3, 3, 15, 15, 1605, 1605` (A110096 gives a(9) = 2397347205).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a110096_R1

open OMA.S_oeis_a110096

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 8 → 0 < a n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110096.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a110096_R1
