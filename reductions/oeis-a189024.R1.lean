import OMAStatements.S_oeis_a189024

-- Reduction oeis-a189024.R1 of oeis-a189024.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (126 < n, n ≤ 5000); H2 is the open tail n > 5000.
-- Search (kit/search/b7.py, numpy sieve, Stewart's criterion for practical numbers): no counterexample for 126 < n ≤ 10^6.
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a189024_R1

open OMA.S_oeis_a189024

/-- Finite range: the statement for `126 < n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 126 < n → n ≤ 5000 → ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a189024.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a189024_R1
