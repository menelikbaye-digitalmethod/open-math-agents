import OMAStatements.S_oeis_a252666

-- Reduction oeis-a252666.R1 of oeis-a252666.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 ≤ n, n ≤ 800); H2 is the open tail n > 800.
-- Search (kit/search/b25.py, exact integers): a witness k < 30000 exists for 3 ≤ n ≤ 840; n = 841 is the first n with no witness k < 30000 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 800; H2 (n > 800) is the open tail.

namespace OMA.R_oeis_a252666_R1

open OMA.S_oeis_a252666

/-- Finite range: the statement for `3 ≤ n` and `n ≤ 800`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 800 → ∃ k : ℕ, pr n ∣ s k

/-- Open tail: the statement for every `n > 800`. -/
def H2 : Prop := ∀ n : ℕ, 800 < n → ∃ k : ℕ, pr n ∣ s k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252666.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 800
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a252666_R1
