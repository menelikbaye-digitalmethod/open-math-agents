import OMAStatements.S_oeis_a237706

-- Reduction oeis-a237706.R1 of oeis-a237706.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): both parts hold for n ≤ 20000.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a237706_R1

open OMA.S_oeis_a237706

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → ((2 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)))

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ((2 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237706.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237706_R1
