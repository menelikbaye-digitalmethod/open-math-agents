import Mathlib

/-!
# A037053: Smallest prime containing exactly n 0's

Source: https://oeis.org/A037053
Credit: @trnorga

For `n ≥ 0`, `a(n)` (OEIS A037053) is the smallest prime whose decimal expansion contains
exactly `n` digits equal to `0`. The entry begins 2, 101, 1009, 10007, 100003, 1000003,
20000003, 100000007, ...

Conjecture (Robert G. Wilson v, in the OEIS entry, verbatim: a prime of this form,
A037053, requires at most three judiciously placed nonzero digits, two on the exterior
and one inside). Formally: for every `n`, every prime `p` that is the least prime with
exactly `n` zeros has at most three nonzero decimal digits. Because such a `p` is 2 or
ends in 1, 3, 7 or 9 and has no leading zero, this says that besides its first and its
last digit `p` has at most one nonzero digit, i.e. all but at most three of its digits
are 0; the two exterior nonzero digits are counted, the interior one is the third.

Conventions:
- `Nat.digits 10 p` is the little-endian list of the decimal digits of `p`, without
  leading zeros, and `Nat.digits 10 0 = []`; so counting the entries equal to 0 counts
  the zeros in the usual decimal expansion of `p`.
- The least element is picked with an explicit `∀ q < p` clause rather than with
  `Nat.find`, so no existence proof is needed for the definition.

Checked out of band against the b-file (n = 0, ..., 1000): every listed term is prime,
has exactly `n` zeros and at most three nonzero digits; for n = 0, ..., 4 a brute force
search over all smaller integers reproduces the listed least prime.

Not stated here (separate conjectures of the same entry, left as remarks): Bob Selcoe's
Conjecture 1, that a term whose zeros form two substrings has first digit 1, and his
Conjecture 2, that terms with two zero substrings outnumber those with one consecutive
string as n grows.
-/

namespace OMA.S_oeis_a037053

/-- `IsLeastPrimeWithNZeros n p` holds when `p` is the smallest prime whose decimal
expansion contains exactly `n` digits `0`. -/
def IsLeastPrimeWithNZeros (n p : ℕ) : Prop :=
  Nat.Prime p ∧ (Nat.digits 10 p).count 0 = n ∧
    ∀ q < p, Nat.Prime q → (Nat.digits 10 q).count 0 ≠ n

/-- The number of nonzero decimal digits of `p`. -/
def nonzeroDigits (p : ℕ) : ℕ :=
  ((Nat.digits 10 p).filter (fun d => d ≠ 0)).length

theorem main :
    ∀ n p : ℕ, IsLeastPrimeWithNZeros n p → nonzeroDigits p ≤ 3 := by
  sorry

end OMA.S_oeis_a037053
