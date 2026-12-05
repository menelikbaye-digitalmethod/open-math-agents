import OMAStatements.S_oeis_a103794

-- Reduction oeis-a103794.R1 of oeis-a103794.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 15); H2 is the open tail n > 15.
-- Search (kit/search/b12.py, gmpy2 + sympy): no counterexample for 1 ≤ n ≤ 40 (witness b ≤ 328).
-- H1 is the finite range n ≤ 15; H2 (n > 15) is the open tail.

namespace OMA.R_oeis_a103794_R1

open OMA.S_oeis_a103794

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 15`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 15 → ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime n - (b - 1) ^ nthPrime n)

/-- Open tail: the statement for every `n > 15`. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime n - (b - 1) ^ nthPrime n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103794.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 15
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103794_R1
