import OMAStatements.S_oeis_a135730
import Mathlib

/-!
# Reduction oeis-a135730.R2: the 3x - 1 problem, starting values below 1000 and the open tail

The statement is the `3x - 1` problem: every `n ≥ 1` reaches `1`, `5` or `17`, the smallest
members of the three known cycles. The cut separates a verified range, as the reduction
`CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways) does for the
`3x + 1` problem.

* `H1`: starting values `1 ≤ n < 1000`, a finite computation (at most `122` steps).
* `H2`: starting values from `1000` on, the open tail.
-/

-- Reduction oeis-a135730.R2 of oeis-a135730
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a135730_R2

/-- Starting values below `1000` reach `1`, `5` or `17`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → ∃ k : ℕ, OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 17

/-- Starting values from `1000` on reach `1`, `5` or `17`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ∃ k : ℕ, OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨ OMA.S_oeis_a135730.threexMinusOne^[k] n = 17

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135730.main := by
  intro h1 h2 n hn
  by_cases c : n < 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a135730_R2
