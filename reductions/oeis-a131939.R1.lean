import OMAStatements.S_oeis_a131939

-- Reduction oeis-a131939.R1 of oeis-a131939.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 20); H2 is the open tail n > 20.
-- Search (kit/search/b13.py, gmpy2 + numpy sieve): no counterexample for 1 ≤ n ≤ 37 (every such gap occurs between consecutive 3-almost-primes below 3·10^6).
-- H1 is the finite range n ≤ 20; H2 (n > 20) is the open tail.

namespace OMA.R_oeis_a131939_R1

open OMA.S_oeis_a131939

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 20`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ m : ℕ, IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧ ∀ j : ℕ, m < j → j < m + n → ¬ IsThreeAlmostPrime j

/-- Open tail: the statement for every `n > 20`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ∃ m : ℕ, IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧ ∀ j : ℕ, m < j → j < m + n → ¬ IsThreeAlmostPrime j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131939.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a131939_R1
