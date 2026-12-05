import OMAStatements.S_oeis_a238289

-- Reduction oeis-a238289.R1 of oeis-a238289.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b21.py, exact integers; sieve to 4·10^7): a(n) exists and is below 3·pr(n)+9 for n ≤ 300.
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a238289_R1

open OMA.S_oeis_a238289

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (0 < a n ∧ a n < 3 * pr n + 9)

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (0 < a n ∧ a n < 3 * pr n + 9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238289.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a238289_R1
