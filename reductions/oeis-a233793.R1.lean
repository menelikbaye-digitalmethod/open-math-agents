import OMAStatements.S_oeis_a233793

-- Reduction oeis-a233793.R1 of oeis-a233793.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b19.py): a witness exists for 2 ≤ n ≤ 10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a233793_R1

open OMA.S_oeis_a233793

/-- Finite range: the statement for `1 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 3000 → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233793.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a233793_R1
