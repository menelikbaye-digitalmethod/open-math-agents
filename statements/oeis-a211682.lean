import Mathlib

/-!
# A211682: prime numbers such that all the substrings of length <= 2 are primes

Source: https://oeis.org/A211682
Credit: @jarrettbranch

A211682 lists the primes all of whose decimal substrings of length at most 2 are primes:
`2, 3, 5, 7, 23, 37, 53, 73, 373, 237373, 537373, ...`. The entry records:
*In contrast to A085823 this sequence seems to be not finite (conjecture).*

Conventions:
* A substring is a block of consecutive decimal digits. The substrings of length 1 are the single
  digits. Those of length 2 are the numbers `10 * d_i + d_(i+1)` formed by two adjacent digits,
  read from the most significant end. A substring with a leading zero would contain the digit `0`,
  which is not prime, so reading it as a number loses nothing.
* `(Nat.digits 10 p).reverse` lists the digits of `p` most significant first.
-/

namespace OMA.S_oeis_a211682

/-- Every decimal substring of `p` of length 1 or 2 is a prime. -/
def ShortSubstringsPrime (p : ℕ) : Prop :=
  let L := (Nat.digits 10 p).reverse
  (∀ d ∈ L, d.Prime) ∧ ∀ (i : ℕ) (h : i + 1 < L.length), (10 * L[i] + L[i + 1]).Prime

/-- The terms of A211682. -/
def terms : Set ℕ := {p | p.Prime ∧ ShortSubstringsPrime p}

/-- OEIS A211682 conjecture: the sequence is infinite. -/
theorem main : terms.Infinite := by
  sorry

end OMA.S_oeis_a211682
