import OMAStatements.S_oeis_a237260

-- Reduction oeis-a237260.R1 of oeis-a237260.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): holds for n ≤ 10^4 (max a(n)/bound 0.998).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a237260_R1

open OMA.S_oeis_a237260

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → (a n : ℝ) < Real.sqrt (6 * n) * Real.log (3 * n)

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → (a n : ℝ) < Real.sqrt (6 * n) * Real.log (3 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237260.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a237260_R1
