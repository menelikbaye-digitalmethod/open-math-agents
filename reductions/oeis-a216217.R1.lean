import OMAStatements.S_oeis_a216217

-- Reduction oeis-a216217.R1 of oeis-a216217.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 40); H2 is the open tail n > 40.
-- Search (kit/search/b17.py, gmpy2/numpy): the iff holds for 2 ≤ n ≤ 90.
-- H1 is the finite range n ≤ 40; H2 (n > 40) is the open tail.

namespace OMA.R_oeis_a216217_R1

open OMA.S_oeis_a216217

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 40`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 40 → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5)

/-- Open tail: the statement for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216217.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a216217_R1
