import OMAStatements.S_oeis_a247975

-- Reduction oeis-a247975.R1 of oeis-a247975.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 800); H2 is the open tail n > 800.
-- Search (kit/search/b24.py, exact integers): a witness m < 10^6 exists for every n ≤ 863; n = 864 is the first n with no witness below 10^6 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 800; H2 (n > 800) is the open tail.

namespace OMA.R_oeis_a247975_R1

open OMA.S_oeis_a247975

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 800`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 800 → ∃ m : ℕ, 0 < m ∧ m + n ∣ prime m ^ 2 + prime n ^ 2

/-- Open tail: the statement for every `n > 800`. -/
def H2 : Prop := ∀ n : ℕ, 800 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ prime m ^ 2 + prime n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247975.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 800
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a247975_R1
