import Mathlib

/-!
# A185101: n written with the minimum number of terms in the base of noncomposites.

Source: https://oeis.org/A185101
Credit: @journeyseeker29-dotcom

A185101 writes `n` in binary over the place values `1, 2, 3, 5, 7, 11, ...` (the noncomposites:
`1` and the primes), using the minimum number of distinct place values summing to `n`.

The entry states that it uses the strong Goldbach conjecture that any integer is the sum of at
most three distinct summands (from the noncomposites), i.e. every `n` is a sum of at most three
distinct noncomposites; this is what guarantees that each term has at most three nonzero digits.

## Formalization notes

* Noncomposite: `1` or a prime (A008578), the place values of the base.
* Distinct summands: a finite set `S` of noncomposites, so each place value is used at most
  once, as in a binary representation.
* Integer is read as positive integer (`n ≥ 1`); `a(0) = 0` is the empty sum and needs no
  summands.
-/

namespace OMA.S_oeis_a185101

/-- A noncomposite number: `1` or a prime (A008578). -/
def IsNoncomposite (n : ℕ) : Prop := n = 1 ∨ n.Prime

/-- The conjecture used by A185101: every positive integer is the sum of at most three distinct
noncomposites. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ m ∈ S, IsNoncomposite m) ∧
      ∑ m ∈ S, m = n := by
  sorry

end OMA.S_oeis_a185101
