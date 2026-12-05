import Mathlib

/-!
# A057746: Even numbers not the sum of a pair of twin even-lucky-numbers

Source: https://oeis.org/A057746
-- Credit: @julianibarz

Statement:
A057746 lists the even numbers not the sum of a pair of twin even-lucky-numbers
(from A045955, A045956). Data: 2, 292, 324, 356, 372, 612, 1074, 1202, 1842.
Comment: Conjectured to be complete. That is, these nine numbers are exactly the
positive even numbers that are not the sum of two twin even-lucky numbers.

Conventions:
- Even-lucky numbers (A045954): Ulam-style sieve started from the even numbers
  2, 4, 6, ...; the first term greater than 2 is 4, so every 4th remaining number is
  removed, then every 6th, and so on (2, 4, 6, 10, 12, 18, 20, 22, 26, 34, ...).
  Encoded by stages: `evenLuckyStage 0 i = 2i + 2`; at stage `k` the survivor
  `L = evenLuckyStage k (k + 1)` is used and every `L`-th remaining number removed, so
  the `i`-th survivor (0-indexed) is `evenLuckyStage k (i + i / (L - 1))`. Positions
  at most `k` no longer change after stage `k`, so the `n`-th even-lucky number is
  `evenLuckyStage n n` (same encoding as statements/oeis-a057748.lean).
- A twin even-lucky number is an even-lucky number `m` with `m + 2` or `m - 2` also
  even-lucky, i.e. a term of A045955 (lower members) or A045956 (upper members).
- Following the OEIS Mathematica program (sums over Tuples of length 2), a sum of a
  pair means `p + q` with `p`, `q` twin even-lucky numbers, not necessarily distinct.
- Even numbers are taken positive (the program ranges over 2, 4, 6, ...).
- Completeness is stated as equality of the set of positive even numbers that are
  not such a sum with the finite set of the nine listed terms.
-/

namespace OMA.S_oeis_a057746

/-- Stages of the even-lucky-number sieve, started from the even numbers. -/
def evenLuckyStage : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 2
  | k + 1, i => evenLuckyStage k (i + i / (evenLuckyStage k (k + 1) - 1))

/-- `m` is an even-lucky number (A045954). -/
def IsEvenLucky (m : ℕ) : Prop := ∃ n : ℕ, evenLuckyStage n n = m

/-- `m` is a twin even-lucky number (a term of A045955 or A045956). -/
def IsTwinEvenLucky (m : ℕ) : Prop :=
  IsEvenLucky m ∧ (IsEvenLucky (m + 2) ∨ (2 ≤ m ∧ IsEvenLucky (m - 2)))

/-- `n` is the sum of a pair of twin even-lucky numbers (repetition allowed). -/
def IsTwinEvenLuckySum (n : ℕ) : Prop :=
  ∃ p q : ℕ, IsTwinEvenLucky p ∧ IsTwinEvenLucky q ∧ p + q = n

/-- The conjecture: A057746 is complete, i.e. the positive even numbers that are not
the sum of two twin even-lucky numbers are exactly the nine listed terms. -/
theorem main :
    {n : ℕ | 0 < n ∧ Even n ∧ ¬ IsTwinEvenLuckySum n} =
      ({2, 292, 324, 356, 372, 612, 1074, 1202, 1842} : Set ℕ) := by
  sorry

end OMA.S_oeis_a057746
