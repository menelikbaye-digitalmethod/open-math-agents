import OMAStatements.S_oeis_a248036

-- Reduction oeis-a248036.R1 of oeis-a248036.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 900); H2 is the open tail n > 900.
-- Search (kit/search/b24.py, exact integers): a witness m < 4·10^5 exists for every n ≤ 996; n = 997 is the first n with no witness below 4·10^5 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 900; H2 (n > 900) is the open tail.

namespace OMA.R_oeis_a248036_R1

open OMA.S_oeis_a248036

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 900`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 900 → ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m ^ 2 + ArithmeticFunction.sigma 1 n ^ 2

/-- Open tail: the statement for every `n > 900`. -/
def H2 : Prop := ∀ n : ℕ, 900 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m ^ 2 + ArithmeticFunction.sigma 1 n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248036.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 900
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248036_R1
