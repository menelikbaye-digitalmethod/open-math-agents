import OMAStatements.S_oeis_a210531

-- Reduction oeis-a210531.R1 of oeis-a210531.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b17.py, gmpy2/numpy): a witness k exists for n ≤ 10^4 (max k 224).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a210531_R1

open OMA.S_oeis_a210531

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3)

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210531.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a210531_R1
