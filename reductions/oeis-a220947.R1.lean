import OMAStatements.S_oeis_a220947

-- Reduction oeis-a220947.R1 of oeis-a220947.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b18.gp): PARI/GP polisirreducible: a prime p ≤ n^2+12 with f p n irreducible exists for 1 ≤ n ≤ 300 (max p 14327).
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a220947_R1

open OMA.S_oeis_a220947

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (f p n)

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (f p n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220947.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a220947_R1
