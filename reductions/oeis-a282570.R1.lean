import OMAStatements.S_oeis_a282570

-- Reduction oeis-a282570.R1 of oeis-a282570.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (51 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (batch2.py): every 51 < n ≤ 2·10^5 is a sum of two multiplicatively perfect numbers (1, p·q, p^3); witnesses need primes below 1000.

namespace OMA.R_oeis_a282570_R1

open OMA.S_oeis_a282570

/-- Finite range: the statement for `51 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 51 < n → n ≤ 1000 → 0 < a n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282570.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a282570_R1
