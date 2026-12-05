import OMAStatements.S_oeis_a341362
import Mathlib

/-!
# Reduction oeis-a341362.R1: the Collatz conjecture, starting values below 1000 and the open tail

The statement is the Collatz conjecture: every `n ≥ 1` reaches `1`. The finite range is the one
of the reduction `CollatzConjecture.collatz_conjecture.R2` of this repository (credit
@Twalways), stated here for this formulation.

* `H1`: starting values `1 ≤ n < 1000`, a finite computation (at most `178` steps).
* `H2`: starting values from `1000` on, the open tail.
-/

-- Reduction oeis-a341362.R1 of oeis-a341362
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a341362_R1

/-- Starting values below `1000` reach `1`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 1000 → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

/-- Starting values from `1000` on reach `1`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341362.main := by
  intro h1 h2 n hn
  by_cases c : n < 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a341362_R1
