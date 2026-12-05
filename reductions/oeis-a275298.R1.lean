import OMAStatements.S_oeis_a275298

-- Reduction oeis-a275298.R1 of oeis-a275298.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b35.py, exact representation counts): a(n) > 0 throughout and every n with a(n) = 1 is in the statement's exception set, checked for n ≤ 10^6 (the n with a(n) = 1 match the listed set exactly).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a275298_R1

open OMA.S_oeis_a275298

/-- Finite range: the statement for `0 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → (0 < a n ∧ (a n = 1 → n ∈ ({1, 3, 4, 7, 8, 12, 16, 23, 24, 40, 47, 71, 167, 311, 599} : Finset ℕ)))

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (0 < a n ∧ (a n = 1 → n ∈ ({1, 3, 4, 7, 8, 12, 16, 23, 24, 40, 47, 71, 167, 311, 599} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275298.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a275298_R1
