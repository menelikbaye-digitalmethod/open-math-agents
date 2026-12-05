import OMAStatements.S_oeis_a123371

-- Reduction oeis-a123371.R1 of A123371: for every n ≥ 1 some 1 + 1^(2n-1) + ... + k^(2n-1) with k > 1 is prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `n = 4`. `H1` is the finite range `1 ≤ n ≤ 4`, with least witnesses `k = 3, 3, 3, 4`
(primes `7, 37, 277, 18701`). `H2` is the open tail `n > 4`; the least witnesses then jump
(`k = 35` for `n = 5`, a 15-digit prime; `k = 183` for `n = 12`).
-/

namespace OMA.R_oeis_a123371_R1

/-- The conjecture for `1 ≤ n ≤ 4`, with explicit witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

/-- The open tail `n > 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123371.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a123371_R1
