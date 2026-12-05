import Mathlib

/-!
# A288603: a(n) = 2*a(n-1) - a(n-3) for n >= 3, where a(0) = 2, a(1) = 4, a(2) = 6, a(3) = 8.

Source: https://oeis.org/A288603
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Name of A288603 (Clark Kimberling, Jun 14 2017), verbatim:
  a(n) = 2*a(n-1) - a(n-3) for n >= 3, where a(0) = 2, a(1) = 4, a(2) = 6, a(3) = 8.
Comment of A288603, verbatim:
  Conjecture:  a(n) is the number of letters (0's and 1's) in the n-th iteration of the mapping
  00->0101, 1->1001, starting with 00; see A288600.

Reading chosen.
* The numbers. Since a(3) = 8 is prescribed, the recurrence is used from n = 4 on, which is what
  the data (2, 4, 6, 8, 12, 18, 28, 44, ...), the generating function
  2*(1 - x^2 - x^3)/(1 - 2*x + x^3) and the Mathematica line
  Join[{2}, LinearRecurrence[{2, 0, -1}, {4, 6, 8}, 40]] of the entry give. Values are taken in
  the integers because of the subtraction.
* The mapping. The entry points to A288600, whose name is: Fixed point of the mapping 00->0101,
  10->1001, starting with 00. Its Mathematica program computes the iterates by
  w(n) = StringReplace[w(n-1), {00 -> 0101, 10 -> 1001}] and lists the lengths of these iterates
  as A288603 conjectured. So the rule written 1->1001 in the comment is read as 10->1001, as in
  A288600 (the literal rule 1->1001 already gives a word of 10 letters at n = 2, not 6).
  StringReplace reads the word from the left; at each position it replaces a block 00 or 10 that
  starts there and continues after the block, and otherwise (a letter followed by 1, or a single
  last letter) it keeps the letter and moves on by one. Words are lists of Booleans, the letter 0
  being false and the letter 1 being true. The n-th iteration is word n, with word 0 = 00 (the
  entry has offset 0 and a(0) = 2 is the length of 00).
This is the same reading as the statement of A288600 (oeis-a288600).
-/

namespace OMA.S_oeis_a288603

/-- A288603: a(0..3) = 2, 4, 6, 8 and a(n) = 2*a(n-1) - a(n-3) for n >= 4. -/
def reference : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | n+4 => 2 * reference (n+3) - reference (n+1)

/-- One application of the mapping 00 -> 0101, 10 -> 1001 (StringReplace, from the left). -/
def rewrite : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: w => [false, true, false, true] ++ rewrite w
  | true :: false :: w => [true, false, false, true] ++ rewrite w
  | false :: true :: w => false :: rewrite (true :: w)
  | true :: true :: w => true :: rewrite (true :: w)

/-- The n-th iteration of the mapping, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

/-- The conjecture: the n-th iteration has a(n) letters, for all n >= 0. -/
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  sorry

end OMA.S_oeis_a288603
