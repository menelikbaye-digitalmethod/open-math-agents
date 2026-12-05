import OMAStatements.S_oeis_a285796

-- Reduction oeis-a285796.R1 of oeis-a285796.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (82 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (batch2.py): every 82 < n ≤ 2·10^5 is a + b with μ(a) = μ(b) = 1 (squarefree, even number of prime factors).

namespace OMA.R_oeis_a285796_R1

open OMA.S_oeis_a285796

/-- Finite range: the statement for `82 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 82 < n → n ≤ 1000 → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ ArithmeticFunction.moebius a = 1 ∧ ArithmeticFunction.moebius b = 1

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ ArithmeticFunction.moebius a = 1 ∧ ArithmeticFunction.moebius b = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285796.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a285796_R1
