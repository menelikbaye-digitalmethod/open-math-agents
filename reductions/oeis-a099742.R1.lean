import OMAStatements.S_oeis_a099742

-- Reduction oeis-a099742.R1 of oeis-a099742.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b12.py, gmpy2 + sympy): no counterexample for 1 ≤ n ≤ 7223 (witness B < 3000).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a099742_R1

open OMA.S_oeis_a099742

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ B : ℕ, 0 < B ∧ IsLesserTwin ((((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat)

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ B : ℕ, 0 < B ∧ IsLesserTwin ((((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099742.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a099742_R1
