import OMAStatements.S_oeis_a177801

-- Reduction oeis-a177801.R1 of A177801: for every L there are L consecutive primes that are all evil.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `5`. `H1` is the finite range, with runs starting at the prime indices `0, 1, 1, 54, 67, 67` (0-indexed) for `L = 0, ..., 5`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a177801_R1

open OMA.S_oeis_a177801

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ L : ℕ, L ≤ 5 → ∃ k : ℕ, ∀ i < L, Evil (Nat.nth Nat.Prime (k + i))

/-- The open tail. -/
def H2 : Prop := ∀ L : ℕ, 5 < L → ∃ k : ℕ, ∀ i < L, Evil (Nat.nth Nat.Prime (k + i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177801.main := by
  intro h1 h2 L
  by_cases h : L ≤ 5
  · exact h1 L h
  · exact h2 L (by omega)

end OMA.R_oeis_a177801_R1
