import Mathlib

/-!
# A089392: Magnanimous primes

Source: https://oeis.org/A089392
Credit: @trnorga

A prime is magnanimous when the digits of its decimal expansion can be split
after any digit and the two pieces, added, give a prime again.  Splitting the
digits of `p` after the last `k` digits, for `1 <= k`, keeps both pieces
nonempty exactly when `10 ^ k <= p`; the sum of the pieces is then
`p / 10 ^ k + p % 10 ^ k` (a leading zero of the lower piece, as in the split
`4 + 01` of `401`, does not change the value).

The entry states: Conjecture: sequence is infinite.  That is the single claim
stated below.  M. F. Hasler's comment of Dec 25 2014 records the opposite
expectation (the sequence is rather expected to be finite); the claim is
nevertheless still labelled a conjecture in the entry, and it is stated as
such, with no change of quantifiers.  The other observations of the entry
(11 is the largest term with all odd digits, 2 the only term with all even
digits, and every term other than 2, 11, 101 consisting of even digits
followed by a final odd digit) are not conjectures and are not stated.

The first terms of the sequence are
2, 3, 5, 7, 11, 23, 29, 41, 43, 47, 61, 67, 83, 89, 101, 227, 229, 281, ...
-/

namespace OMA.S_oeis_a089392

/-- A number is magnanimous when it is prime and every splitting of its
decimal digits into a nonempty prefix and a nonempty suffix yields a prime. -/
def Magnanimous (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ k : ℕ, 1 ≤ k → 10 ^ k ≤ p → Nat.Prime (p / 10 ^ k + p % 10 ^ k)

/-- The magnanimous primes, as a set. -/
def a : Set ℕ := {p | Magnanimous p}

/-- Conjecture: the sequence of magnanimous primes is infinite. -/
theorem main : a.Infinite := by
  sorry

end OMA.S_oeis_a089392
