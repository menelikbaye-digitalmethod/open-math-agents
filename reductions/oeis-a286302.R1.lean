import OMAStatements.S_oeis_a286302

-- Reduction oeis-a286302.R1 of oeis-a286302.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (10404 < n, n ≤ 12000); H2 is the open tail n > 12000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 10404 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 12000; H2 (n > 12000) is the open tail.

namespace OMA.R_oeis_a286302_R1

open OMA.S_oeis_a286302

/-- Finite range: the statement for `10404 < n` and `n ≤ 12000`. -/
def H1 : Prop := ∀ n : ℕ, 10404 < n → n ≤ 12000 → 2 ≤ a133364 n

/-- Open tail: the statement for every `n > 12000`. -/
def H2 : Prop := ∀ n : ℕ, 12000 < n → 2 ≤ a133364 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286302.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 12000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a286302_R1
