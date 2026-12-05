import OMAStatements.S_oeis_a259915

-- Reduction oeis-a259915.R1 of oeis-a259915.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 140); H2 is the open tail n > 140.
-- Search (kit/search/b26.py, exact integers): a witness k ≤ 10^6 exists for n ≤ 145; n = 146 is the first n with no witness k ≤ 10^6 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 140; H2 (n > 140) is the open tail.

namespace OMA.R_oeis_a259915_R1

open OMA.S_oeis_a259915
open ArithmeticFunction

/-- Finite range: the statement for `0 < n` and `n ≤ 140`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 140 → ∃ k : ℕ, 0 < k ∧ IsSquare (Nat.totient k) ∧ IsSquare (sigma 1 (k * n))

/-- Open tail: the statement for every `n > 140`. -/
def H2 : Prop := ∀ n : ℕ, 140 < n → ∃ k : ℕ, 0 < k ∧ IsSquare (Nat.totient k) ∧ IsSquare (sigma 1 (k * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259915.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 140
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a259915_R1
