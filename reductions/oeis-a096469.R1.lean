import OMAStatements.S_oeis_a096469

-- Reduction oeis-a096469.R1 of A096469: for every n ≥ 1 some m ≥ 1 makes the concatenation m^n ... m^1 m^0 prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `3`. `H1` is the finite range, with least witnesses `m = 1, 2, 9` (primes `11, 421, 7298191`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a096469_R1

open OMA.S_oeis_a096469

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (concatPowers m n)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ∃ m : ℕ, 1 ≤ m ∧ Nat.Prime (concatPowers m n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096469.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a096469_R1
