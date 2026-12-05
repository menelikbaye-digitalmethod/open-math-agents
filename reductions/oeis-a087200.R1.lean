import OMAStatements.S_oeis_a087200

-- Reduction oeis-a087200.R1 of oeis-a087200.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 40); H2 is the open tail n > 40.
-- Search (kit/search/b11.py, gmpy2): no counterexample for 1 ≤ n ≤ 120.
-- H1 is the finite range n ≤ 40; H2 (n > 40) is the open tail.

namespace OMA.R_oeis_a087200_R1

open OMA.S_oeis_a087200

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 40`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 40 → (a n).Prime

/-- Open tail: the statement for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087200.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a087200_R1
