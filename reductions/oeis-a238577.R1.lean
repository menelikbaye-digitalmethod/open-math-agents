import OMAStatements.S_oeis_a238577

-- Reduction oeis-a238577.R1 of oeis-a238577.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 300); H2 is the open tail n > 300.
-- Search (kit/search/b21.py, exact integers; sieve to 4·10^7): both parts hold for 2 ≤ n ≤ 600.
-- H1 is the finite range n ≤ 300; H2 (n > 300) is the open tail.

namespace OMA.R_oeis_a238577_R1

open OMA.S_oeis_a238577

/-- Finite range: the statement for `1 < n` and `n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)

/-- Open tail: the statement for every `n > 300`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238577.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a238577_R1
