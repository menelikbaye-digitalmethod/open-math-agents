import OMAStatements.S_oeis_a094709

-- Reduction oeis-a094709.R1 of A094709: for every n ≥ 1 some k < prime(n)# makes prime(n)# - k and prime(n)# + k both prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `3`. `H1` is the finite range, with witnesses `k = 0, 1, 1` for the primorials `2, 6, 30`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a094709_R1

open OMA.S_oeis_a094709

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094709.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a094709_R1
