import OMAStatements.S_oeis_a068704

-- Reduction oeis-a068704.R1 of A068704: for every n ≥ 1 some concatenation n^k n^(k-1) ... n 1 is prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `n = 10`. `H1` is the finite range `1 ≤ n ≤ 10`, with least witnesses
`k = 1, 2, 1, 1, 2, 1, 1, 2, 2, 1` (primes `11, 421, 31, 41, 2551, 61, 71, 6481, 8191, 101`).
`H2` is the open tail `n > 10`; already `n = 11` has no prime with `k < 60` (thousands of digits).
-/

namespace OMA.R_oeis_a068704_R1

open OMA.S_oeis_a068704

/-- The conjecture for `1 ≤ n ≤ 10`, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k)

/-- The open tail `n > 10`. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068704.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a068704_R1
