import Mathlib.Data.Nat.Basic

/-!
# A288673: the length of the n-th iterate of the mapping 00->0110, 10->000

Source: https://oeis.org/A288673 (OEIS Foundation, CC BY-SA 4.0)
Credit: @marcusbuffett

Entry (Clark Kimberling, Jun 15 2017), offset 1: 2-limiting word of the mapping 00->0110, 10->000,
starting with 00. The 2-limiting word is the limit of the n-th iterates for n == 2 mod 3.
Data: 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, ...
Conjecture (verbatim): the number of letters (0's and 1's) in the n-th iterate is given by
A288468(n).

Reading chosen: A288468 is the positions of 1 in A288466 (2, 4, 6, 9, 11, ...), a different
mapping, while the iterates of 00->0110, 10->000 have 2, 4, 5, 8, 13, ... letters. The citation is
read as a typo for A288668 (2, 4, 5, 8, 13, ...): the companion entry A288665, the 0-limiting word
of the same mapping, states this conjecture with A288668, and A288668 itself records it (see
A288665 there). `main` states that conjecture: the n-th iterate has A288668(n) letters, with
A288668 given independently by its recurrence a(n) = a(n-2) + 2 a(n-3), a(0) = 2, a(1) = 4,
a(2) = 5. The definitions follow the merged statement oeis-a288668 (by @blakestone-x).

`rewrite` is one pass of StringReplace with the rules 00 -> 0110 and 10 -> 000 over a finite word
(false = 0, true = 1), read from the left: each match consumes two letters, and a letter that
starts no match (a letter before a 1, or a final letter) is copied. `word n` is the n-th iterate,
starting with 00.
-/

namespace OMA.S_oeis_a288673

def rewrite : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | false :: false :: w => [false, true, true, false] ++ rewrite w
  | true :: false :: w => [false, false, false] ++ rewrite w
  | b :: true :: w => b :: rewrite (true :: w)
termination_by w => w.length

/-- The n-th iterate of the mapping, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => rewrite (word n)

/-- A288668: a(n) = a(n-2) + 2 a(n-3) with a(0) = 2, a(1) = 4, a(2) = 5. -/
def reference : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | n + 3 => reference (n+1) + 2*reference n

/-- The n-th iterate has A288668(n) letters, for every n >= 0. -/
theorem main : ∀ n : ℕ, (word n).length = reference n := by
  sorry

end OMA.S_oeis_a288673
