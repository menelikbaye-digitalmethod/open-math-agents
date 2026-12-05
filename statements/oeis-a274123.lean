import Mathlib

/-!
# A274123: the prime gap 6 is eventually a most frequently occurring gap

Source: https://oeis.org/A274123
Credit: @trnorga

A274123 records the primes at which the identity of the most frequently
occurring prime gap changes (the entry derives it from the frequencies
`F(g,p)`, the number of gaps of size `g` among the primes up to the prime
just after `p`). The entry states:

  Up to large values of n, 6 is conjectured to be the most occurring gap.
  See link Polignac's conjecture. If this conjecture is true the sequence
  is finite.

That is the claim formalised here: for all sufficiently large primes `p`,
the number of prime gaps of size 6 among the primes up to `p` is at least
the number of gaps of any other size `g`. Ties are allowed, which is the
reading used by the entry itself: at the prime 113 the gaps 2 and 4 are
jointly the most frequent, and 6 is never claimed to occur strictly more
often than every other gap anywhere in the entry.

`gapCount g p` counts the gaps of size `g` that start at a prime `q` with
`3 <= q <= p`; since the gap starting at `q` ends at the next prime, this
is exactly the entry's `F(g, p)` for `p` prime, up to the harmless shift
of the endpoint to the prime after `p`. The definitions of `nextPrimeGap`
and `gapCount` are taken verbatim from the house formalisation of the
neighbouring entry A274122 (`statements/oeis-a274122.lean`), so that the
counts and the indexing agree across the two statements.

The entry also observes the consequence recorded here as a remark, not as
part of the statement: this claim makes A274123 finite, because a new term
needs a gap that beats the running maximum, and beyond the point where 6
leads, no other gap can do that.
-/

namespace OMA.S_oeis_a274123

/-- The distance from p to the least prime strictly greater than p. -/
noncomputable def nextPrimeGap (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1)) - p

/-- The number of gaps of size g starting at primes from 3 through p. -/
noncomputable def gapCount (g p : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 3 p).filter fun q => q.Prime ∧ nextPrimeGap q = g).card

/-- A274123: for all sufficiently large primes `p` and every gap size `g`,
the gaps of size 6 among the primes up to `p` are at least as numerous as
the gaps of size `g`. -/
theorem main : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → ∀ g : ℕ, gapCount g p ≤ gapCount 6 p := by
  sorry

end OMA.S_oeis_a274123
