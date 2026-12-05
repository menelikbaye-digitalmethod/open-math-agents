import OMAStatements.S_oeis_a187785

-- Reduction oeis-a187785.R1 of oeis-a187785.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (48624 < n, n ≤ 100000); H2 is the open tail n > 100000.
-- Search (kit/search/b7.py, numpy sieve, Stewart's criterion for practical numbers): no counterexample for 48624 < n ≤ 10^6 (n ≠ 76106).
-- H1 is the finite range n ≤ 100000; H2 (n > 100000) is the open tail.

namespace OMA.R_oeis_a187785_R1

open OMA.S_oeis_a187785

/-- Finite range: the statement for `48624 < n` and `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, 48624 < n → n ≤ 100000 → n ≠ 76106 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

/-- Open tail: the statement for every `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → n ≠ 76106 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187785.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a187785_R1
