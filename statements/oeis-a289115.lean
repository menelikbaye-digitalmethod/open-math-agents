import Mathlib

/-!
# A289115: the iterates of 00->0010, 01->011, 10->001 have A289115(n) letters

Source: https://oeis.org/A289115
Credit: @ivillar

Status: open conjecture (Clark Kimberling, Jun 28 2017), as listed in the entry.

A289115 (offset 0, Clark Kimberling, Jun 28 2017) is defined by its name:
a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - 2*a(n-4) + a(n-5) for n >= 10, a(0) = 2, a(1) = 4,
a(2) = 7, a(3) = 12, a(4) = 20, a(5) = 32, a(6) = 50, a(7) = 77, a(8) = 116, a(9) = 174;
data 2, 4, 7, 12, 20, 32, 50, 77, 116, 174, 260, 386, 571, 843, ...

Comment of the entry: Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate
of the mapping 00->0010, 01->011, 10->001, starting with 00; see A289112.

Formalization notes:
* Words are lists of Booleans, the letter 0 being `false` and the letter 1 being `true`.
* `step` is one application of the mapping as in the Mathematica program of A289112
  (StringReplace[w, {00 -> 0010, 01 -> 011, 10 -> 001}]): the word is read from the left; where a
  block 00, 01 or 10 starts, it is replaced and reading continues after the block; any other
  letter (a 1 followed by a 1, or a single last letter) is kept and reading moves on by one letter.
* `word n` is the n-th iterate: `word 0` is 00 (the 0th iterate, matching a(0) = 2), and
  `word (n + 1) = step (word n)`.
* `a` is A289115 as defined by its name; its values are taken in ℤ because of the subtractions.
* `main` is the conjecture: for every n >= 0, the n-th iterate has a(n) letters.
-/

namespace OMA.S_oeis_a289115

/-- One application of the mapping 00 -> 0010, 01 -> 011, 10 -> 001, reading from the left. -/
def step : List Bool → List Bool
  | false :: false :: rest => false :: false :: true :: false :: step rest
  | false :: true :: rest => false :: true :: true :: step rest
  | true :: false :: rest => false :: false :: true :: step rest
  | x :: rest => x :: step rest
  | [] => []

/-- The n-th iterate of the mapping, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (word n)

/-- A289115, by its name: a(0..9) = 2, 4, 7, 12, 20, 32, 50, 77, 116, 174 and
a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - 2*a(n-4) + a(n-5) for n >= 10. -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 12
  | 4 => 20
  | 5 => 32
  | 6 => 50
  | 7 => 77
  | 8 => 116
  | 9 => 174
  | n + 10 => 3 * a (n + 9) - 3 * a (n + 8) + 2 * a (n + 7) - 2 * a (n + 6) + a (n + 5)

/-- Kimberling's conjecture: the n-th iterate has a(n) letters, for every n >= 0. -/
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = a n := by
  sorry

end OMA.S_oeis_a289115
