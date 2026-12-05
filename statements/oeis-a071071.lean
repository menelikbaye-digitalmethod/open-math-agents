import Mathlib

/-!
# A071071: Minimal "powers of 2" set in base 10

Source: https://oeis.org/A071071
Credit: @jarrettbranch

A071071 lists the minimal "powers of 2" set in base 10: `1, 2, 4, 8, 65536`. Any power of 2
contains at least one of these terms in its decimal expansion. The entry records:
*Conjectured by J. Shallit to be complete.*

Conventions:
* "Minimal set" is Shallit's notion (J. Shallit, *Minimal primes*). A number `x` is a subword of `y`
  when the decimal string of `x` can be obtained from that of `y` by deleting zero or more digits,
  i.e. it is a (scattered) subsequence. The minimal set of a language is the set of its members that
  have no other member as a subword. For the five listed terms, "subsequence" and "contiguous
  substring" differ only for `65536`. We use Shallit's subsequence order, the one under which
  minimal sets are defined.
* `Nat.digits 10 n` lists the decimal digits of `n` least significant first. A list is a sublist of
  another exactly when the same holds for the reversed lists (`List.reverse_sublist`), so the
  subword relation can be read on `Nat.digits` directly.
* "Complete" means that the minimal set of the decimal powers of 2 is exactly
  `{1, 2, 4, 8, 65536}`.
-/

namespace OMA.S_oeis_a071071

/-- `x` is a subword of `y` in base 10: the digits of `x` form a subsequence of the digits of `y`. -/
def IsSubword (x y : ℕ) : Prop := List.Sublist (Nat.digits 10 x) (Nat.digits 10 y)

/-- The minimal set of the powers of 2 in base 10: powers of 2 with no other power of 2 as a
subword. -/
def minimalPowersOfTwo : Set ℕ :=
  {m | (∃ k : ℕ, m = 2 ^ k) ∧ ∀ k : ℕ, IsSubword (2 ^ k) m → 2 ^ k = m}

/-- Shallit's conjecture (OEIS A071071): the minimal set of powers of 2 in base 10 is
`{1, 2, 4, 8, 65536}`. -/
theorem main : minimalPowersOfTwo = {1, 2, 4, 8, 65536} := by
  sorry

end OMA.S_oeis_a071071
