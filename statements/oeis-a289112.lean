import Mathlib

/-!
# A289112: Fixed point of the mapping 00->0010, 01->011, 10->001, starting with 00.

Source: https://oeis.org/A289112
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Comment of A289112 (the entry is by Clark Kimberling, Jun 28 2017), verbatim:
  Conjecture: the number of letters (0's and 1's) in the n-th iterate of the mapping is given by
  A289115.
The iterates are those of the entry's Mathematica program, whose first six iterates the entry lists
(00, 0010, 0010001, 001000100101, 00100010010001011011, 00100010010001011001001101100111):
w(0) = 00 and w(n) = StringReplace[w(n-1), {00 -> 0010, 01 -> 011, 10 -> 001}]. StringReplace
reads the word from the left; at each position it replaces a block 00, 01, or 10 that starts there
and continues after the block, and otherwise (a letter 1 followed by 1, or a single last letter)
it keeps the letter and moves on by one. Words are lists of Booleans, the letter 0 being false and
the letter 1 being true.
A289115 (offset 0) is defined by its name, verbatim:
  a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - 2*a(n-4) + a(n-5) for n >= 10, a(0) = 2, a(1) = 4,
  a(2) = 7, a(3) = 12, a(4) = 20, a(5) = 32, a(6) = 50, a(7) = 77, a(8) = 116, a(9) = 174.
Its values are taken in the integers because of the subtractions. The n-th iterate is w(n), n >= 0,
as A289115 has offset 0 and A289115(0) = 2 is the length of the starting word 00 (the program's
line Table[StringLength[w[n]], {n, 0, 20}], marked A289115 conjectured, gives 2, 4, 7, 12, ...).
-/

namespace OMA.S_oeis_a289112

/-- One application of the mapping 00 -> 0010, 01 -> 011, 10 -> 001 (StringReplace, from the left). -/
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

/-- A289115: a(0..9) = 2, 4, 7, 12, 20, 32, 50, 77, 116, 174 and
a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - 2*a(n-4) + a(n-5) for n >= 10. -/
def A289115 : ℕ → ℤ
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
  | n + 10 => 3 * A289115 (n + 9) - 3 * A289115 (n + 8) + 2 * A289115 (n + 7) -
      2 * A289115 (n + 6) + A289115 (n + 5)

/-- The conjecture: the n-th iterate has A289115(n) letters, for all n >= 0. -/
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = A289115 n := by
  sorry

end OMA.S_oeis_a289112
