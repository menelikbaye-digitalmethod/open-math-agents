import Mathlib

/-!
# A082770: a(n) = smallest palindromic prime that begins with A082768(n) and contains more than
twice the number of digits in A082768(n), or 0 if no such number exists.

Source: https://oeis.org/A082770
Credit: @trnorga

Conjecture (comment in A082770): no entry is zero.

A082768 (https://oeis.org/A082768) is the sequence of numbers that begin with 1, 3, 7 or 9,
with offset 1 and first terms `1, 3, 7, 9, 10, 11, 12, ...`.

Conventions:
* numbers are written in base 10;
* `p` *begins with* `m` when the decimal digits of `m` form an initial segment of those of `p`;
  for `m >= 1` this is exactly `p / 10 ^ k = m` for some `k`, which is how `BeginsWith` is
  defined;
* a number belongs to A082768 when it begins, in the same sense, with one of the digits
  `1, 3, 7, 9`;
* a palindrome is a natural number whose list of decimal digits equals its reverse;
* `digitCount n` is the number of decimal digits of `n`.

An entry `a(n)` is zero exactly when there is no palindromic prime `p` that begins with
`A082768(n)` and satisfies `digitCount p > 2 * digitCount (A082768(n))`. Since A082768 lists all
of its members, the conjecture `no entry is zero` is stated as: every member `m` of A082768 is
the beginning of some palindromic prime with more than `2 * digitCount m` digits.

Remark (not part of the statement): the entry also remarks that usually `digitCount p = 2k + 1`
where `k = digitCount m`, and that the first exception is `m = 92` with `p = 9200029`; that
question is answered in the entry and is not conjectural.
-/

namespace OMA.S_oeis_a082770

/-- `p` begins with `m` in base 10: the decimal digits of `m` are an initial segment of those
of `p`. -/
def BeginsWith (p m : ℕ) : Prop :=
  ∃ k : ℕ, p / 10 ^ k = m

/-- `m` is a term of A082768: its decimal expansion begins with 1, 3, 7 or 9. -/
def InA082768 (m : ℕ) : Prop :=
  ∃ d ∈ ({1, 3, 7, 9} : Finset ℕ), BeginsWith m d

/-- `n` is a base-10 palindrome. -/
def IsPalindrome (n : ℕ) : Prop :=
  (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- The number of decimal digits of `n`. -/
def digitCount (n : ℕ) : ℕ :=
  (Nat.digits 10 n).length

/-- The conjecture: no entry of A082770 is zero, i.e. every term of A082768 is the beginning of
some palindromic prime with more than twice as many decimal digits. -/
theorem main :
    ∀ m : ℕ, InA082768 m →
      ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p m ∧
        2 * digitCount m < digitCount p := by
  sorry

end OMA.S_oeis_a082770
