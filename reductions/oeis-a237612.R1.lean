import OMAStatements.S_oeis_a237612

-- Reduction oeis-a237612.R1 of oeis-a237612.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): a witness k exists for n ≤ 2000.
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a237612_R1

open OMA.S_oeis_a237612

/-- Finite range: the statement for `0 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237612.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237612_R1
