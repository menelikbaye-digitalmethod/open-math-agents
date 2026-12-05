import OMAStatements.S_oeis_a283450

-- Reduction oeis-a283450.R1 of oeis-a283450.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b29.py): holds for n ≤ 400 (least p ≤ 94933; primality by gmpy2 BPSW+MR, probable primes, not certified).
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a283450_R1

open OMA.S_oeis_a283450

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ (n * (p ^ n - 1) + 1).Prime

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧ (n * (p ^ n - 1) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283450.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a283450_R1
