import OMAStatements.S_oeis_a209320

-- Reduction oeis-a209320.R1 of oeis-a209320.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b16.py, gmpy2/numpy): a witness exists for 3 ≤ n ≤ 10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a209320_R1

open OMA.S_oeis_a209320

/-- Finite range: the statement for `2 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 3000 → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1)

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧ IsPractical (q - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209320.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a209320_R1
