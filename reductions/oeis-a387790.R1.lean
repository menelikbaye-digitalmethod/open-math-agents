import OMAStatements.S_oeis_a387790

-- Reduction oeis-a387790.R1 of oeis-a387790.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (5340 ≤ n, n ≤ 8000); H2 is the open tail n > 8000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 5340 ≤ n ≤ 2·10^5.
-- H1 is the finite range n ≤ 8000; H2 (n > 8000) is the open tail.

namespace OMA.R_oeis_a387790_R1

open OMA.S_oeis_a387790

/-- Finite range: the statement for `5340 ≤ n` and `n ≤ 8000`. -/
def H1 : Prop := ∀ n : ℕ, 5340 ≤ n → n ≤ 8000 → ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n

/-- Open tail: the statement for every `n > 8000`. -/
def H2 : Prop := ∀ n : ℕ, 8000 < n → ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387790.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a387790_R1
