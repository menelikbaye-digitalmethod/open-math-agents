import OMAStatements.S_oeis_a075469

-- Reduction oeis-a075469.R1 of A075469: for every n ≥ 2 some m < n^n makes n^n - m and n^n + m both prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `6`. `H1` is the finite range, with least witnesses `m = 1, 4, 15, 42, 7`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a075469_R1

open OMA.S_oeis_a075469

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 6 → ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075469.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a075469_R1
