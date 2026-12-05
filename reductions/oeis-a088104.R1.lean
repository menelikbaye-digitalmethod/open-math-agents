import OMAStatements.S_oeis_a088104

-- Reduction oeis-a088104.R1 of oeis-a088104.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b11.py, gmpy2): no counterexample for 1 ≤ n ≤ 300.
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a088104_R1

open OMA.S_oeis_a088104

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088104.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a088104_R1
