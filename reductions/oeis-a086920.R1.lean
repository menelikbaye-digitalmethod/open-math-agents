import OMAStatements.S_oeis_a086920

-- Reduction oeis-a086920.R1 of A086920: for every n ≥ 1 some k > 0 makes (k written n times)1 prime (a(n) > 0).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `7`. `H1` is the finite range, with least witnesses `k = 1, 3, 2, 3, 3, 3, 3` (primes `11, 331, 2221, 33331, ...`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a086920_R1

open OMA.S_oeis_a086920

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 7 → 0 < a n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 7 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086920.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 7
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a086920_R1
