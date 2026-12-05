import OMAStatements.S_oeis_a244290

-- Reduction oeis-a244290.R1 of oeis-a244290.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b23.py, exact integers; sieve to 4·10^7): a witness q exists for 2 ≤ n ≤ 2000.
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a244290_R1

open OMA.S_oeis_a244290

/-- Finite range: the statement for `1 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1000 → ∃ q : ℕ, q.Prime ∧ q < P n ^ 2 ∧ ∃ c d x y : ℤ, (q : ℤ) = x ^ 2 + y ^ 2 ∧ c ^ 2 + d ^ 2 = (P n : ℤ) ∧ c * x + d * y = 1

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ q : ℕ, q.Prime ∧ q < P n ^ 2 ∧ ∃ c d x y : ℤ, (q : ℤ) = x ^ 2 + y ^ 2 ∧ c ^ 2 + d ^ 2 = (P n : ℤ) ∧ c * x + d * y = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244290.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a244290_R1
