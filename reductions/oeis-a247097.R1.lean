import OMAStatements.S_oeis_a247097

-- Reduction oeis-a247097.R1 of oeis-a247097.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b23.py, exact integers; sieve to 4·10^7): a witness m exists for 2 ≤ n ≤ 10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a247097_R1

open OMA.S_oeis_a247097

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 3000 → ∃ m : ℕ, 0 < m ∧ (Nat.nth Nat.Prime (n - 1) + m).Prime ∧ (Nat.nth Nat.Prime n + m).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ m : ℕ, 0 < m ∧ (Nat.nth Nat.Prime (n - 1) + m).Prime ∧ (Nat.nth Nat.Prime n + m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247097.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a247097_R1
