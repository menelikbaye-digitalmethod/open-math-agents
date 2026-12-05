import OMAStatements.S_oeis_a178916

-- Reduction oeis-a178916.R1 of oeis-a178916.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 15); H2 is the open tail n > 15.
-- Search (kit/search/b14.py, gmpy2 + numpy): holds for 1 < n ≤ 40 and all k ≤ n.
-- H1 is the finite range n ≤ 15; H2 (n > 15) is the open tail.

namespace OMA.R_oeis_a178916_R1

open OMA.S_oeis_a178916

/-- Finite range: the statement for `1 < n` and `n ≤ 15`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 15 → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ p : ℕ, p.Prime ∧ k * n.factorial + 1 ≤ p ∧ (p : ℝ) ≤ k * n.factorial + 3 * n * Real.log n ^ 2

/-- Open tail: the statement for every `n > 15`. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ p : ℕ, p.Prime ∧ k * n.factorial + 1 ≤ p ∧ (p : ℝ) ≤ k * n.factorial + 3 * n * Real.log n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178916.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 15
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a178916_R1
