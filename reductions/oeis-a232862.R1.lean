import OMAStatements.S_oeis_a232862

-- Reduction oeis-a232862.R1 of oeis-a232862.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 60); H2 is the open tail n > 60.
-- Search (kit/search/b19.py): every residue r < n is hit for n ≤ 200.
-- H1 is the finite range n ≤ 60; H2 (n > 60) is the open tail.

namespace OMA.R_oeis_a232862_R1

open OMA.S_oeis_a232862

/-- Finite range: the statement for `0 < n` and `n ≤ 60`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 60 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ^ 2 + 6 ∧ (Nat.nth Nat.Prime (k - 1) - k) % n = r

/-- Open tail: the statement for every `n > 60`. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ^ 2 + 6 ∧ (Nat.nth Nat.Prime (k - 1) - k) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232862.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 60
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232862_R1
