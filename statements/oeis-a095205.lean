import Mathlib

/-!
# A095205: greedy sequence keeping the decimal digit frequencies (almost) uniform

Source: https://oeis.org/A095205

Name (from the entry): Least nonnegative integer not already in the sequence such that the
frequency of digits in the entire sequence is as close to a uniform distribution as possible.
A difference in frequency of at most 1 across all digits is allowed, and that difference must
always be in favor of digits closer to 0.

Data: 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 45, 67, 89, 102, 34, 56, 78, 90, 12, 43, ...

Conjecture (comment of the entry, Amarnath Murthy, Jun 06 2004):
Obviously no term contains identical digits and eventually for some m,
a(m) = 1023456789 = a(n) for all n > m. Let d = number of numbers containing all distinct
digits, using digits 0 to 9, then is it conjectured that: m is not equal to d, i.e., m < d.
Question: what is m?

Formalization notes.
* Offset 0, as in the entry: a(0) = 0, a(1) = 1, ...
* Digits are decimal digits. `decDigits n` lists the digits of n (in Lean, `Nat.digits 10 0` is
  the empty list, so the number 0 is given its single digit 0 explicitly; the term a(0) = 0
  contributes one digit 0). `freq l i` is the number of occurrences of the digit i in all the
  numbers of the list l together.
* The frequency rule of the name: after each term, for all digits i < j we have
  freq(j) <= freq(i) <= freq(j) + 1 (at most one apart, and never in favor of the larger
  digit). This is `Allowed`, and it is exactly the test `verify` of the Python script of
  Micah Manary linked from the entry (consecutive digit frequencies differ by 0 or 1, with at
  most one difference 1); with this rule the definition below reproduces the b-file
  (a(0..1000)) of the entry.
* `terms n` is the list a(0), ..., a(n-1); a(n) is the least k not in that list such that the
  list extended by k is `Allowed`. If no such k existed the value 0 is used; this case never
  occurs (numbers with eleven or more digits are always available) and plays no role below.
* The comment presupposes that 1023456789 occurs in the sequence, at index m. Since the terms
  are pairwise distinct by definition, m is unique; the words = a(n) for all n > m cannot be
  meant literally (the sequence has no repeated terms) and are not part of the claim. The
  statement asserts that 1023456789 does occur, and that its index m satisfies m < d.
* d = the number of natural numbers whose decimal digits are pairwise distinct (0 included),
  that is the cardinality of the set of k such that `decDigits k` has no duplicates. This set
  is finite (such numbers have at most ten digits); d = 8877691.
-/

namespace OMA.S_oeis_a095205

/-- The decimal digits of n, least significant first; 0 has the single digit 0. -/
def decDigits (n : ℕ) : List ℕ := if n = 0 then [0] else Nat.digits 10 n

/-- The number of occurrences of the digit i in the decimal expansions of the numbers in l. -/
def freq (l : List ℕ) (i : ℕ) : ℕ := (l.flatMap decDigits).count i

/-- The digit frequencies of l differ by at most 1, never in favor of the larger digit. -/
def Allowed (l : List ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ 9 → freq l j ≤ freq l i ∧ freq l i ≤ freq l j + 1

/-- k is a candidate for the term following the terms l. -/
def Admissible (l : List ℕ) (k : ℕ) : Prop := k ∉ l ∧ Allowed (l ++ [k])

open Classical in
/-- The least admissible candidate after the terms l (0 if there were none). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if h : ∃ k, Admissible l k then Nat.find h else 0

/-- terms n = [a(0), ..., a(n-1)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- A095205: a(n). -/
noncomputable def a (n : ℕ) : ℕ := next (terms n)

/-- d: the number of natural numbers with pairwise distinct decimal digits. -/
noncomputable def d : ℕ := Nat.card {k : ℕ // (decDigits k).Nodup}

/-- 1023456789 occurs in the sequence, and its index m satisfies m < d. -/
theorem main : (∃ m : ℕ, a m = 1023456789) ∧ ∀ m : ℕ, a m = 1023456789 → m < d := by
  sorry

end OMA.S_oeis_a095205
