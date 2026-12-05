import OMAStatements.S_oeis_a084746

-- Reduction oeis-a084746.R1 of A084746: for every n ≥ 2 some n^k - k with k ≥ 1 is prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `n = 10`. `H1` is the finite range `2 ≤ n ≤ 10`, where the least `k` is small
(`k = 2, 1, 1, 2, 1, 2, 1, 2, 3`, giving the primes `2, 2, 3, 23, 5, 47, 7, 79, 997`). `H2` is the
open tail `n > 10`; already `n = 11` needs `k = 18` (a 19-digit prime) and `n = 23` needs
`k = 110`, so no uniform small witness exists.
-/

namespace OMA.R_oeis_a084746_R1

/-- The conjecture for `2 ≤ n ≤ 10`, with explicit small witnesses. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 → ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime

/-- The open tail `n > 10`. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084746.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a084746_R1
