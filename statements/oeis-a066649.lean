import Mathlib

/-!
# A066649: Primes of the form a^2 + b^3 with a, b > 0.

Source: https://oeis.org/A066649
Credit: @chmillera-hub

The entry records that, on a conjecture discussed in a 2025 preprint of Merikoski, this
sequence is infinite. The statement below is that infinitude.

The first terms are `2 = 1 ^ 2 + 1 ^ 3`, `5 = 2 ^ 2 + 1 ^ 3` and `17 = 4 ^ 2 + 1 ^ 3`, and
`233 = 15 ^ 2 + 2 ^ 3` is a term.
-/

namespace OMA.S_oeis_a066649

/-- There are infinitely many primes of the form `a ^ 2 + b ^ 3` with `a` and `b` positive
integers. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 3}.Infinite := by
  sorry

end OMA.S_oeis_a066649
