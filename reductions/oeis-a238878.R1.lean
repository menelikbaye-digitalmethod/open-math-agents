import OMAStatements.S_oeis_a238878

-- Reduction oeis-a238878.R1 of oeis-a238878.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 50); H2 is the open tail n > 50.
-- Search (kit/search/b21.py, exact integers; sieve to 4·10^7): both parts hold for n ≤ 120 (exact count of k).
-- H1 is the finite range n ≤ 50; H2 (n > 50) is the open tail.

namespace OMA.R_oeis_a238878_R1

open OMA.S_oeis_a238878

/-- Finite range: the statement for `0 < n` and `n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 50 → ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 4, 5, 19, 77} : Finset ℕ)))

/-- Open tail: the statement for every `n > 50`. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 4, 5, 19, 77} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238878.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a238878_R1
