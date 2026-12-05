import OMAStatements.S_oeis_a401787

-- Reduction oeis-a401787.R1 of oeis-a401787.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (5 ≤ n, n ≤ 200); H2 is the open tail n > 200.
-- Search (kit/search/a401787.py, numpy sieve to 4·10^8): for 5 ≤ n ≤ 13712 the next quadruplet after A007530(n) already lies in (p+8, 2(p+8)).
-- H1 is the finite range n ≤ 200; H2 (n > 200) is the open tail.

namespace OMA.R_oeis_a401787_R1

open OMA.S_oeis_a401787

/-- Finite range: the statement for `5 ≤ n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 200 → 1 ≤ a n

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 1 ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401787.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a401787_R1
