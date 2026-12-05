import Mathlib

/-!
# A206332: Complement of A092754.

Source: https://oeis.org/A206332
Credit: @kristianstoyl

Comment line of the entry:
  Conjecture: these are the positions words in A076478 that start with 0 and end with 1.
  - Clark Kimberling, Jul 14 2021

Conventions.
* A092754 (offset 1): a(1) = 1, a(2n) = 2a(n) + 1, a(2n+1) = 2a(n) + 2 (`A092754 0 = 0` is a
  convention and is not used).
* A206332 is the complement of A092754 in the positive integers; it is represented by the set of
  its terms, `A206332 = {m >= 1 : m is not a term of A092754}`.
* A076478 is the binary Champernowne sequence, the concatenation of the words w(1), w(2), ... =
  0, 1, 00, 01, 10, 11, 000, 001, ... (all binary words of length 1, 2, 3, ... in numerical order).
  The position of a word is its index in this list, and by the formula line of A076478
  'To get the m-th binary vector, write m+1 in base 2 and remove the initial 1' the m-th word is
  `word m` (binary digits of m+1, most significant first, without the leading 1).
* The claim is read as an equality of sets: the terms of A206332 are exactly the positions m >= 1
  for which w(m) starts with 0 and ends with 1.

Remark. As written, the claim fails already at the first term: 2 is a term of A206332 but
w(2) = 1, and w(4) = 01 starts with 0 and ends with 1 although 4 = A092754(3) is not a term. The
indexing of positions used here is the one of the related entries: A346303 ('Positions of words in
A076478 that start with 0 and end with 0') begins 1, 3, 7, 9, 15, ..., and indeed w(1) = 0,
w(3) = 00, w(7) = 000, w(9) = 010. The later comment of Jul 18 2021 in A076478 lists A206332 as
the positions of the binary expansions of the positive integers, i.e. of the words that start
with 1. The statement below is the comment line of A206332 as written.

Data check: the positive integers m < 64 outside `A092754 1, ..., A092754 99` are
2, 5, 6, 11, 12, 13, 14, 23, ..., 30, 47, ..., 62, which are the first 31 terms listed in A206332,
and `A092754 1..16` = 1, 3, 4, 7, 8, 9, 10, 15, 16, ..., 22, 31 agree with A092754.
-/

namespace OMA.S_oeis_a206332

/-- A092754: a(1) = 1, a(2n) = 2a(n) + 1, a(2n+1) = 2a(n) + 2. -/
def A092754 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then 2 * A092754 ((n + 2) / 2) + 1 else 2 * A092754 ((n + 2) / 2) + 2
decreasing_by all_goals omega

/-- The terms of A206332: the positive integers that are not terms of A092754. -/
def A206332 : Set ℕ := {m | 0 < m ∧ ∀ n : ℕ, 1 ≤ n → A092754 n ≠ m}

/-- The m-th word of A076478 (m >= 1): the binary digits of m + 1, most significant digit first,
with the initial 1 removed. -/
def word (m : ℕ) : List ℕ := ((Nat.digits 2 (m + 1)).reverse).tail

/-- The comment line: the terms of A206332 are the positions of the words of A076478 that start
with 0 and end with 1. -/
theorem main :
    A206332 = {m : ℕ | 0 < m ∧ (word m).head? = some 0 ∧ (word m).getLast? = some 1} := by
  sorry

end OMA.S_oeis_a206332
