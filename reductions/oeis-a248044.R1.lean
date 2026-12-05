import OMAStatements.S_oeis_a248044

-- Reduction oeis-a248044.R1 of oeis-a248044.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b24.py, exact integers): a witness m < 10^6 exists for every n ≤ 510; n = 511 is the first n with no witness below 10^6 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a248044_R1

open OMA.S_oeis_a248044

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 500 → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248044.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248044_R1
