import OMAStatements.S_oeis_a066868

-- Reduction oeis-a066868.R1 of A066868: for every n some k ≥ 1 makes n + (sum of the first k safe primes) prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `60`. `H1` is the finite range, with the least `k` for each `n ≤ 60` (at most 17, using the safe primes up to 479).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a066868_R1

open OMA.S_oeis_a066868

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 60 → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n + ∑ i ∈ Finset.range k, Nat.nth IsSafePrime i)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n + ∑ i ∈ Finset.range k, Nat.nth IsSafePrime i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066868.main := by
  intro h1 h2 n
  by_cases h : n ≤ 60
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a066868_R1
