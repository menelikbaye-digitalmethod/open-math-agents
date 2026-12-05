import OMAStatements.S_oeis_a186189

-- Reduction oeis-a186189.R1 of oeis-a186189.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b15.py, gmpy2/numpy): holds for n ≤ 10^6.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a186189_R1

open OMA.S_oeis_a186189

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧ (countTwos^[j]) n ≤ 1} k ∧ (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1)

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧ (countTwos^[j]) n ≤ 1} k ∧ (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186189.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a186189_R1
