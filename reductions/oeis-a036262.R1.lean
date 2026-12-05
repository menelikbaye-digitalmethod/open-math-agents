import OMAStatements.S_oeis_a036262
import Mathlib

/-!
# Reduction oeis-a036262.R1: Gilbreath's conjecture, rows up to 500 and the open tail

The statement is Gilbreath's conjecture: every row `k ≥ 1` of the table of iterated absolute
differences of the primes starts with `1`. The cut is the one of the reduction
`Gilbreath.gilbreath_conjecture.R1` of this repository (credit @marcusbuffett), stated here for
this formulation.

* `H1`: rows `1` to `500`, a finite computation on the first `501` primes.
* `H2`: rows beyond `500`, the open tail.
-/

-- Reduction oeis-a036262.R1 of oeis-a036262
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a036262_R1

/-- Rows `1` to `500` start with `1`. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ 500 → OMA.S_oeis_a036262.T k 0 = 1

/-- Rows beyond `500` start with `1`: the open tail. -/
def H2 : Prop := ∀ k : ℕ, 500 < k → OMA.S_oeis_a036262.T k 0 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036262.main := by
  intro h1 h2 k hk
  by_cases c : k ≤ 500
  · exact h1 k hk c
  · exact h2 k (by omega)

end OMA.R_oeis_a036262_R1
