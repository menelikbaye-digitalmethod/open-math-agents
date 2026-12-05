import OMAStatements.S_oeis_a097587

-- Reduction oeis-a097587.R1 of oeis-a097587.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 50); H2 is the open tail n > 50.
-- Search (kit/search/b11.py, gmpy2): no counterexample for 1 ≤ n ≤ 150.
-- H1 is the finite range n ≤ 50; H2 (n > 50) is the open tail.

namespace OMA.R_oeis_a097587_R1

open OMA.S_oeis_a097587

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧ (primorial (Nat.nth Nat.Prime (n - 1)) + m).Prime

/-- Open tail: the statement for every `n > 50`. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧ (primorial (Nat.nth Nat.Prime (n - 1)) + m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097587.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a097587_R1
