import OMAStatements.S_oeis_a306471

-- Reduction oeis-a306471.R1 of oeis-a306471.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b32.py, exact integers; small-n cross-check by brute force): at least two representations for every n ≤ 10^6.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a306471_R1

open OMA.S_oeis_a306471

/-- Finite range: the statement for `0 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → 1 < a n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306471.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a306471_R1
