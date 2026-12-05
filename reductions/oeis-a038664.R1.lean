import OMAStatements.S_oeis_a038664

-- Reduction oeis-a038664.R1 of oeis-a038664.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 40); H2 is the open tail n > 40.
-- Search (kit/search/b9.py, gmpy2 + numpy sieve): no counterexample for 1 ≤ n ≤ 78 (every gap 2n, n < 79, occurs between consecutive primes below 2·10^7).
-- H1 is the finite range n ≤ 40; H2 (n > 40) is the open tail.

namespace OMA.R_oeis_a038664_R1

open OMA.S_oeis_a038664

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 40`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 40 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q

/-- Open tail: the statement for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038664.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a038664_R1
