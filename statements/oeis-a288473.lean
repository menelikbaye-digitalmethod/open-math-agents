import Mathlib

/-!
# A288473: the iterates of 00->0101, 1->011 have A288476(n) letters

Source: https://oeis.org/A288473
Credit: @ivillar

Status: open conjecture (Clark Kimberling, Jun 11 2017), as listed in the entry.

A288473 (offset 1, Clark Kimberling, Jun 11 2017): 1-limiting word of the mapping 00->0101,
1->011, starting with 00. The entry lists the iterates, starting with 00: 00, 0101, 00110011,
01010110110101011011, ...

Comment of the entry: Conjecture: the number of letters (0's and 1's) in the n-th iterate is
given by A288476(n).

A288476 (offset 0) is defined by its name: a(n) = a(n-1) + 4*a(n-2) - 2*a(n-3), where a(0) = 2,
a(1) = 4, a(2) = 8; data 2, 4, 8, 20, 44, 108, 244, 588, ...

Formalization notes:
* Words are lists of Booleans, the letter 0 being `false` and the letter 1 being `true`.
* `step` is one application of the mapping as in the Mathematica program of the entry
  (StringReplace[w, {00 -> 0101, 1 -> 011}]): the word is read from the left; a block 00 is
  replaced by 0101 and a letter 1 by 011, and reading continues after the block; a letter 0 that is
  not followed by 0 (a 0 before a 1, or a single last 0) is kept and reading moves on by one letter.
* `word n` is the n-th iterate: `word 0` is 00 (the program's w[0]; A288476(0) = 2 is its length),
  and `word (n + 1) = step (word n)`.
* `A288476` is defined by its name; its values are taken in ℤ because of the subtraction.
* `main` is the conjecture: for every n >= 0, the n-th iterate has A288476(n) letters.
-/

namespace OMA.S_oeis_a288473

/-- One application of the mapping 00 -> 0101, 1 -> 011, reading from the left. -/
def step : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | true :: w => [false, true, true] ++ step w
  | false :: true :: w => false :: ([false, true, true] ++ step w)
  | false :: false :: w => [false, true, false, true] ++ step w

/-- The n-th iterate of the mapping, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (word n)

/-- A288476, by its name: a(0) = 2, a(1) = 4, a(2) = 8 and
a(n) = a(n-1) + 4*a(n-2) - 2*a(n-3) for n >= 3. -/
def A288476 : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | n + 3 => A288476 (n + 2) + 4 * A288476 (n + 1) - 2 * A288476 n

/-- Kimberling's conjecture: the n-th iterate has A288476(n) letters, for every n >= 0. -/
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = A288476 n := by
  sorry

end OMA.S_oeis_a288473
