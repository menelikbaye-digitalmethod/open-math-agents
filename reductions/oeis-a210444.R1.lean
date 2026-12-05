import OMAStatements.S_oeis_a210444

-- Reduction oeis-a210444.R1 of oeis-a210444.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (911 < n, n ≤ 5000); H2 is the open tail n > 5000.
-- Search (kit/search/a210444.py, gmpy2 + sympy factorint, Stewart's criterion): every 911 < n ≤ 10^5 has a witness k < n (largest least k = 38184).
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a210444_R1

open OMA.S_oeis_a210444

/-- Finite range: the statement for `911 < n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 911 < n → n ≤ 5000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210444.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a210444_R1
