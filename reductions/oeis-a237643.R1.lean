import OMAStatements.S_oeis_a237643

-- Reduction oeis-a237643.R1 of oeis-a237643.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 300); H2 is the open tail n > 300.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): every residue is hit for n ≤ 1000.
-- H1 is the finite range n ≤ 300; H2 (n > 300) is the open tail.

namespace OMA.R_oeis_a237643_R1

open OMA.S_oeis_a237643

/-- Finite range: the statement for `0 < n` and `n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 300 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Nat.nth Nat.Prime (n - 1) ∧ Nat.primeCounting (k * n) % n = r

/-- Open tail: the statement for every `n > 300`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Nat.nth Nat.Prime (n - 1) ∧ Nat.primeCounting (k * n) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237643.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237643_R1
