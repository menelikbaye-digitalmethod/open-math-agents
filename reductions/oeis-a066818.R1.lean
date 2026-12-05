import OMAStatements.S_oeis_a066818

-- Reduction oeis-a066818.R1 of oeis-a066818.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 2000); H2 is the open tail n > 2000.
-- Search (kit/search/b10.py, gmpy2 + numpy sieve): no counterexample for 1 ≤ n ≤ 10^5 (largest least k = 113).
-- H1 is the finite range n ≤ 2000; H2 (n > 2000) is the open tail.

namespace OMA.R_oeis_a066818_R1

open OMA.S_oeis_a066818

/-- Finite range: the statement for `0 < n` and `n ≤ 2000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 2000 → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime

/-- Open tail: the statement for every `n > 2000`. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066818.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a066818_R1
