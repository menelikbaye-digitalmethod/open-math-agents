import Mathlib

/-!
# A319430: First differences of the tribonacci representation numbers (A003726 or A278038).

Source: https://oeis.org/A319430
Credit: @xor2k

N. J. A. Sloane (Sep 30 2018), in the formula section of A319430:
  Conjecture: All terms are of the form ceiling(2^k/7) for some k (cf. A046630), and all numbers
  of the form ceiling(2^k/7) occur.
  Conjecture (continued): Furthermore, new values of ceiling(2^k/7) (that is, new records) appear
  at n = 0, 6, 12, 23, 43, 80, 148, 273, ..., which (apart from the start) are the tribonacci
  numbers minus 1, A000073 - 1, or A089068.

All linked claims of the two sentences are stated, as one conjunction:
1. every term a(n) equals ceiling(2^k/7) for some k;
2. every number ceiling(2^k/7) is a term;
3. the positions where a value appears for the first time are exactly the positions of the
   records (the parenthesis: new values, that is, new records);
4. the record positions are exactly n = 0 and the numbers A000073(j) - 1 with j ≥ 6, that is
   6, 12, 23, 43, 80, 148, 273, ...

Not stated: the third formula line of the entry (Shallit, Oct 02 2018: a(n) = ceiling(2^i/7) iff
the tribonacci representation of n+1 ends in i zeros) is a separate, later statement by another
author; the two comments of the entry (runs of ones, A275925, A319431) are separate observations.

Conventions and reading choices:
* A003726 by its own name: numbers with no 3 adjacent 1's in binary expansion. `NoThreeOnes m`
  says that no three consecutive binary digits of m (positions i, i+1, i+2) are all 1.
  A003726 has offset 1 and A278038 (the same numbers written in binary) has offset 0; the
  differences have offset 0. `t n` is the n-th such number counted from 0 (t 0 = 0), so
  t n = A003726(n+1), and a(n) = t (n+1) - t n, which gives a(0) = 1 as in the DATA.
* A000073 by its own name: `trib` with trib 0 = trib 1 = 0, trib 2 = 1 and
  trib (n+3) = trib (n+2) + trib (n+1) + trib n.
* ceiling(2^k/7) is the ceiling of the rational number 2^k/7, for k = 0, 1, 2, ... (the values
  1, 1, 1, 2, 3, 5, 10, 19, ...; A046630 is this sequence from k = 2 on).
* A record is a position n with a(m) < a(n) for all m < n (so n = 0 is a record); a new value
  is a position n with a(m) ≠ a(n) for all m < n.
* Apart from the start: the first terms of A000073 - 1 are -1, -1, 0, 0, 1, 3, 6, 12, 23, ...;
  the list of the conjecture is 0 followed by the terms from index 6 on. The position 0 is listed
  separately and the tribonacci indices are taken j ≥ 6 (positions 1 and 3 are not records).
  A000073(j) - 1 = n is written n + 1 = trib j. A089068(j) = A000073(j+2) - 1 gives the same
  numbers and is not defined separately.

Numerical check: a Python copy of these definitions gives a(0..) = 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
1, 1, 3, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 5, ...; compared with DATA: identical for the first 105
terms (all terms of the entry). For the terms below 2^16 the record positions and the positions
of new values are both 0, 6, 12, 23, 43, 80, 148, 273, 503, 926, 1704, 3135, 5767, 10608.
-/

namespace OMA.S_oeis_a319430

/-- No 3 adjacent 1's in the binary expansion of m (A003726). -/
def NoThreeOnes (m : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (m.testBit i = true ∧ m.testBit (i + 1) = true ∧ m.testBit (i + 2) = true)

/-- The n-th number with no 3 adjacent 1's in binary, counted from 0: t n = A003726(n+1). -/
noncomputable def t (n : ℕ) : ℕ := Nat.nth NoThreeOnes n

/-- A319430 (offset 0): first differences of A003726. -/
noncomputable def a (n : ℕ) : ℕ := t (n + 1) - t n

/-- A000073, the tribonacci numbers 0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, ... -/
def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | (n + 3) => trib (n + 2) + trib (n + 1) + trib n

/-- Sloane's conjecture and its continuation. -/
theorem main :
    (∀ n : ℕ, ∃ k : ℕ, a n = ⌈(2 : ℚ) ^ k / 7⌉₊) ∧
    (∀ k : ℕ, ∃ n : ℕ, a n = ⌈(2 : ℚ) ^ k / 7⌉₊) ∧
    (∀ n : ℕ, (∀ m : ℕ, m < n → a m ≠ a n) ↔ (∀ m : ℕ, m < n → a m < a n)) ∧
    (∀ n : ℕ, (∀ m : ℕ, m < n → a m < a n) ↔ (n = 0 ∨ ∃ j : ℕ, 6 ≤ j ∧ n + 1 = trib j)) := by
  sorry

end OMA.S_oeis_a319430
