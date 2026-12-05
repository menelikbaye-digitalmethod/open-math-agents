import OMAStatements.S_oeis_a261628

-- Reduction oeis-a261628.R1 of oeis-a261628.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (6 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 6 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a261628_R1

open OMA.S_oeis_a261628

/-- Finite range: the statement for `6 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261628.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a261628_R1
