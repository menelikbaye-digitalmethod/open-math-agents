import Mathlib

/-!
# Does π have infinitely many 1s in its decimal expansion?

Source: https://mathoverflow.net/questions/421375
Credit: @jarrettbranch

The question: *Are there any proofs of whether specific sequences of numbers are infinitely
occurring in π? For instance, is there a formal proof that 1 is infinitely occurring in the decimal
expansion of π?*

Conventions:
* The `n`-th decimal digit of `π` after the point is `⌊π · 10^n⌋ mod 10`.
* `main` states that the digit `1` occurs infinitely often.
-/

namespace OMA.S_mo_421375

/-- The question of mo-421375: the digit `1` occurs infinitely often in the decimal expansion of
`π`. -/
theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ⌊Real.pi * 10 ^ n⌋ % 10 = 1 := by
  sorry

end OMA.S_mo_421375
