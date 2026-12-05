import OMAStatements.S_oeis_a261598

-- Reduction oeis-a261598.R1 of oeis-a261598.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3329 < n, n ≤ 8000); H2 is the open tail n > 8000.
-- Search (kit/search/b5.py, exact bignum): every n with 3329 < n ≤ 30000 has a zero base-60 digit in F_n.
-- H1 is a finite check of 4671 Fibonacci numbers; H2 (all n > 8000) is the open tail.

namespace OMA.R_oeis_a261598_R1

open OMA.S_oeis_a261598

/-- Finite range: the statement for `3329 < n` and `n ≤ 8000`. -/
def H1 : Prop := ∀ n : ℕ, 3329 < n → n ≤ 8000 → digitProduct n = 0

/-- Open tail: the statement for every `n > 8000`. -/
def H2 : Prop := ∀ n : ℕ, 8000 < n → digitProduct n = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261598.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a261598_R1
