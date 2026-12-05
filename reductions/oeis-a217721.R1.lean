import OMAStatements.S_oeis_a217721

-- Reduction oeis-a217721.R1 of oeis-a217721.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b17.py, gmpy2/numpy): holds for 2 ≤ n ≤ 10^5 (only boundary case n = 2: 4 - 1 = 3 is prime); 200-bit arithmetic.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a217721_R1

open OMA.S_oeis_a217721

/-- Finite range: the statement for `1 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217721.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a217721_R1
