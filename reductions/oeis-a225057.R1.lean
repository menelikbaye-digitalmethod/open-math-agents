import OMAStatements.S_oeis_a225057

-- Reduction oeis-a225057.R1 of oeis-a225057.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 50); H2 is the open tail n > 50.
-- Search (kit/search/b18.py, gmpy2/numpy): a witness p exists for n ≤ 150 (max p 497677).
-- H1 is the finite range n ≤ 50; H2 (n > 50) is the open tail.

namespace OMA.R_oeis_a225057_R1

open OMA.S_oeis_a225057

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ n - 1) ∧ Nat.Prime (p * 6 ^ n + 1)

/-- Open tail: the statement for every `n > 50`. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ n - 1) ∧ Nat.Prime (p * 6 ^ n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225057.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a225057_R1
