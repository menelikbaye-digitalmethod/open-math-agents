import Mathlib

/-!
# A223893: number of partitions of `n` into at most three distinct primes

Source: https://oeis.org/A223893
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A223893(n) (offset 1) is the number of partitions of `n` into at most three distinct primes:
0, 1, 1, 0, 2, 0, 2, 1, 1, 2, 1, 2, ... For instance `a(21) = 3` as
`21 = 2+19 = 3+5+13 = 3+7+11`.

Conjecture (OEIS comment): the sequence shows a stronger version of the Goldbach conjecture,
that for `n > 6`, `n` has partitions with at most three distinct primes; that is, `a(n) > 0`
for all `n > 6`.

Formalization notes:
* A partition into at most three distinct primes is a finite set of at most three primes
  with sum `n` (one, two or three parts; a prime `n` is the one-part partition of itself).
* The listed terms are zero exactly at `n = 1, 4, 6`.
-/

namespace OMA.S_oeis_a223893

/-- Every `n > 6` is the sum of a set of at most three distinct primes. -/
theorem main :
    ∀ n : ℕ, 6 < n → ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  sorry

end OMA.S_oeis_a223893
