import OMAStatements.S_oeis_a210476

-- Reduction oeis-a210476.R1 of oeis-a210476.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 50); H2 is the open tail n > 50.
-- Search (kit/search/b17.py, gmpy2/numpy): a(n) found and a(n)+4 prime for 2 ≤ n ≤ 51, n ≠ 7 (search limit 4·10^6 for n ≥ 52).
-- H1 is the finite range n ≤ 50; H2 (n > 50) is the open tail.

namespace OMA.R_oeis_a210476_R1

open OMA.S_oeis_a210476

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 50 → n ≠ 7 → (a n).Prime ∧ (a n + 4).Prime

/-- Open tail: the statement for every `n > 50`. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → n ≠ 7 → (a n).Prime ∧ (a n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210476.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a210476_R1
