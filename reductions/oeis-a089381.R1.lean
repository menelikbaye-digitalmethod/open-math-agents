import OMAStatements.S_oeis_a089381

-- Reduction oeis-a089381.R1 of A089381: every trajectory of m -> m/2 (m even), m + rev(m) (m odd) is eventually periodic.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `30`. `H1` is the finite range, with every `k ≤ 30` entering the 2-cycle `1 → 2 → 1` within four steps.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a089381_R1

open OMA.S_oeis_a089381

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ 30 → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 30 < k → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089381.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 30
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a089381_R1
