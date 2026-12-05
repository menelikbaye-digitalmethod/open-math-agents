import OMAStatements.S_oeis_a103960

-- Reduction oeis-a103960.R1 of oeis-a103960.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b37.py): holds for n ≤ 10^5 (least p ≤ 727; sieve to 4·10^7, gmpy2 BPSW above, exact below 2^64).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a103960_R1

open OMA.S_oeis_a103960

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧ (prime n * p - 2).Prime

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧ (prime n * p - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103960.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103960_R1
