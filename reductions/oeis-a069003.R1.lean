import OMAStatements.S_oeis_a069003

-- Reduction oeis-a069003.R1 of oeis-a069003.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b10.py, gmpy2 + numpy sieve): no counterexample for 1 ≤ n ≤ 10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a069003_R1

open OMA.S_oeis_a069003

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → (∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ))

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → (∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069003.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a069003_R1
