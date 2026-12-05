import OMAStatements.S_oeis_a339268

-- Reduction oeis-a339268.R1 of oeis-a339268.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b33.py): holds for n ≤ 3000 (witness up to 2136 bits; probable primes, not certified).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a339268_R1

open OMA.S_oeis_a339268
open Classical in

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → 0 < a n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339268.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a339268_R1
