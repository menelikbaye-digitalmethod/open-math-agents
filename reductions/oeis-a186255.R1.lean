import OMAStatements.S_oeis_a186255

-- Reduction oeis-a186255.R1 of oeis-a186255.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b15.py, gmpy2/numpy): no counterexample for n ≤ 10^6 (u n = 0 occurs 9 times, each with 3n+2 prime).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a186255_R1

open OMA.S_oeis_a186255

/-- Finite range: the statement for `2 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 3000 → u n = 0 → (3 * n + 2).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → u n = 0 → (3 * n + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186255.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a186255_R1
