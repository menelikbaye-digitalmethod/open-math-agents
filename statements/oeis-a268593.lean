import Mathlib

/-!
# A268593: The largest of three distinct primes, a > b > c > 0, such that each of the
following four numbers are also prime: a+b+c, a+b-c, a-b+c, a-b-c, regardless of sign.

Source: https://oeis.org/A268593

Conjecture (from the entry, comments): "A set of seven primes defined by the rules above
may be called a 'Prime Septet'. ... Once found, the following three properties of these
septets are observed without exception for 'a' values up to prime(800), resulting in these
conjectures:
  1. a-b-c = +-3.
  2. b > a/2.
  3. 5 <= c < a/2.
  4. If a prime p >= 3 belongs to one Prime Septet, then it belongs to an infinite number
     of Prime Septets."
The entry then says: "The first three conjectures can be used to accelerate the search
for prime septets."

Formalization notes.
* This file states the first three conjectures, the three properties of every prime
  septet, as one conjunction. The fourth conjecture (infinitely many septets through a
  given prime) is a statement of a different kind and is not part of this statement.
* `IsSeptet a b c` says: a, b, c are primes with a > b > c > 0, and the absolute values of
  a+b+c, a+b-c, a-b+c, a-b-c (computed in ℤ, "regardless of sign") are prime.
* "b > a/2" is written 2*b > a and "c < a/2" is written 2*c < a, which are equivalent
  over the rationals. "a-b-c = +-3" is stated in ℤ.
* The sequence itself (the values a occurring in some septet) is `IsTerm`; it is given
  for reference and to check the data, the conjecture is about all septets.
-/

namespace OMA.S_oeis_a268593

/-- (a, b, c) is a prime septet: primes a > b > c > 0 such that |a+b+c|, |a+b-c|, |a-b+c|
and |a-b-c| are prime. -/
def IsSeptet (a b c : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ 0 < c ∧ c < b ∧ b < a ∧
    (((a : ℤ) + b + c).natAbs).Prime ∧ (((a : ℤ) + b - c).natAbs).Prime ∧
    (((a : ℤ) - b + c).natAbs).Prime ∧ (((a : ℤ) - b - c).natAbs).Prime

/-- a is a term of A268593: the largest prime of some prime septet. -/
def IsTerm (a : ℕ) : Prop := ∃ b < a, ∃ c < b, IsSeptet a b c

theorem main : ∀ a b c : ℕ, IsSeptet a b c →
    ((a : ℤ) - b - c = 3 ∨ (a : ℤ) - b - c = -3) ∧ a < 2 * b ∧ 5 ≤ c ∧ 2 * c < a := by
  sorry

end OMA.S_oeis_a268593
