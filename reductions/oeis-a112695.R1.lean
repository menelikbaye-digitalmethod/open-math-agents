import OMAStatements.S_oeis_a112695
import Mathlib

/-!
# Reduction oeis-a112695.R1: the Collatz conjecture, starting values below 1000 and the open tail

The statement is the Collatz conjecture: every `n ≥ 1` reaches the cycle `4, 2, 1`. The finite
range is the one of the reduction `CollatzConjecture.collatz_conjecture.R2` of this repository
(credit @Twalways), stated here for this formulation.

* `H1`: starting values `1 ≤ n < 1000`, a finite computation.
* `H2`: starting values from `1000` on, the open tail.
-/

-- Reduction oeis-a112695.R1 of oeis-a112695
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a112695_R1

/-- Starting values below `1000` reach the cycle. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 1000 → ∃ k : ℕ, OMA.S_oeis_a112695.IsInCollatzCycle (Nat.iterate OMA.S_oeis_a112695.collatz k n)

/-- Starting values from `1000` on reach the cycle: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ∃ k : ℕ, OMA.S_oeis_a112695.IsInCollatzCycle (Nat.iterate OMA.S_oeis_a112695.collatz k n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a112695.main := by
  intro h1 h2 n hn
  by_cases c : n < 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a112695_R1
