import OMAStatements.S_oeis_a237656

-- Reduction oeis-a237656.R1 of oeis-a237656.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 150); H2 is the open tail n > 150.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): every residue is hit for n ≤ 446.
-- H1 is the finite range n ≤ 150; H2 (n > 150) is the open tail.

namespace OMA.R_oeis_a237656_R1

open OMA.S_oeis_a237656

/-- Finite range: the statement for `0 < n` and `n ≤ 150`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 150 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r

/-- Open tail: the statement for every `n > 150`. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237656.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 150
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237656_R1
