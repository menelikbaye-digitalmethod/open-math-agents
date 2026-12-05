import OMAStatements.S_oeis_a059958

-- Reduction oeis-a059958.R1 of A059958: Smallest number m such that m*(m+1) has at least n distinct prime factors.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `n = 7`. `H1` is the finite range `1 ≤ n ≤ 7`: here `a n` and `base n - 1` are
`1, 2, 5, 14, 65, 209, 714` (both sides agree; checked numerically for `n ≤ 11`), so `H1`
is a finite computation over `m < 715`. `H2` is the open tail `n > 7`, which is Wilson's
conjecture that the first `m` with `ω(m(m+1)) ≥ n` always has `ω(m(m+1))` exactly `n`.
-/

namespace OMA.R_oeis_a059958_R1

open OMA.S_oeis_a059958

/-- The conjecture for `1 ≤ n ≤ 7`, a finite computation. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 7 → a n = base n - 1

/-- The open tail `n > 7`. -/
def H2 : Prop := ∀ n : ℕ, 7 < n → a n = base n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059958.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 7
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a059958_R1
