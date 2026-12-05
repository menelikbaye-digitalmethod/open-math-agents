import OMAStatements.S_oeis_a390107

-- Reduction oeis-a390107.R1 of oeis-a390107.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b31.py): holds for n ≤ 5000 (Kummer carry test for each prime factor; least m ≤ 54).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a390107_R1

open OMA.S_oeis_a390107

/-- Finite range: the statement for `0 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ m : ℕ, 0 < m ∧ m ^ 2 ≤ 3 * n + 4 ∧ Nat.Coprime (m * (n - 1) + 1) ((m * n ^ 2).choose (m * n))

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ m : ℕ, 0 < m ∧ m ^ 2 ≤ 3 * n + 4 ∧ Nat.Coprime (m * (n - 1) + 1) ((m * n ^ 2).choose (m * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390107.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a390107_R1
