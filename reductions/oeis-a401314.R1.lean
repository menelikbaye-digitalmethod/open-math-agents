import OMAStatements.S_oeis_a401314
import Mathlib

/-!
# Reduction oeis-a401314.R1: a Collatz-like map on even numbers, arguments below 1000 and the open tail

The statement says that the iteration of `step` from `2 n` reaches `2` for every `n`. The cut
separates a verified range, as the reduction `CollatzConjecture.collatz_conjecture.R2` of this
repository (credit @Twalways) does for the Collatz map.

* `H1`: `n < 1000`, a finite computation (at most `146` steps).
* `H2`: `n ≥ 1000`, the open tail.
-/

-- Reduction oeis-a401314.R1 of oeis-a401314
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a401314_R1

/-- The iteration from `2 n` reaches `2` for `n < 1000`. -/
def H1 : Prop := ∀ n : ℕ, n < 1000 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

/-- The iteration from `2 n` reaches `2` for `n ≥ 1000`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401314.main := by
  intro h1 h2 n
  by_cases c : n < 1000
  · exact h1 n c
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1
