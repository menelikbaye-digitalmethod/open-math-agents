import OMAStatements.S_mo_509825
import Mathlib

/-!
# Reduction mo-509825.R1: primes `an + b` and `bn + a` with `a, b < n`, `n ≤ 1000` and the open tail

The statement asks for every `n > 2` positive `a, b < n`, `(a, b) ≠ (1, 1)`, with `an + b` and
`bn + a` both prime. The question reports no counterexample for `2 < n ≤ 5 · 10^6`, and a comment
of R. Israel finds `a = 1` with the least `b > 1` of OEIS A120223 below `n` for `3 ≤ n ≤ 10^6`;
no proof is known. The cut separates a verified range, as the reduction
`CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways) does for the
`3x + 1` problem.

* `H1`: `2 < n ≤ 1000`, a finite computation (`a = 1`, `b ≤ 91` suffices).
* `H2`: `n > 1000`, the open tail.
-/

-- Reduction mo-509825.R1 of mo-509825
-- Credit: @gitprivclaude

namespace OMA.R_mo_509825_R1

/-- The statement for `2 < n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 1000 → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧
  (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

/-- The statement for `n > 1000`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧
  (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_509825.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_mo_509825_R1
