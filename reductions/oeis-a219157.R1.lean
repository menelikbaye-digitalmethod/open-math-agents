import OMAStatements.S_oeis_a219157

-- Reduction oeis-a219157.R1 of oeis-a219157.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (30000 < n, n ≤ 40000); H2 is the open tail n > 40000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 30000 < n ≤ 2·10^5 (excluding the four listed n).
-- H1 is the finite range n ≤ 40000; H2 (n > 40000) is the open tail.

namespace OMA.R_oeis_a219157_R1

open OMA.S_oeis_a219157

/-- Finite range: the statement for `30000 < n` and `n ≤ 40000`. -/
def H1 : Prop := ∀ n : ℕ, 30000 < n → n ≤ 40000 → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

/-- Open tail: the statement for every `n > 40000`. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219157.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a219157_R1
