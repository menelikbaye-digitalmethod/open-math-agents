import OMAStatements.S_oeis_a179481

-- Reduction oeis-a179481.R1 of oeis-a179481.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b14.py, gmpy2 + numpy): every record of per for 2 ≤ n ≤ 3000 has 2n-1 prime.
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a179481_R1

open OMA.S_oeis_a179481

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 500 → (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) → (2 * n - 1).Prime

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) → (2 * n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179481.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a179481_R1
