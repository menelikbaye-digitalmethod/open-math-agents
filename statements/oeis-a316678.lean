import Mathlib

/-!
# A316678: Smallest numbers leading in n steps to a term that repeats itself, according to the rule explained in A316650 (and hereunder in the Comment section).

Source: https://oeis.org/A316678
Credit: @sobrien032

Eric Angelini and Jean-Marc Falcoz, July 10, 2018 (OEIS revision #17).

"It is conjectured, when iterating the idea explained in A316650 ("Result when n is divided by the sum of its digits and the resulting integer is concatenated to the remainder"), that all integers will end either on a fixed point (the first ones are listed in A052224) or grow forever [10 is an example of a simple pattern: 10,100,1000,10000,100000,. . .]"

The starting values are the positive integers, the domain of the decimal rule. For input `x`,
let `s` be its decimal digit sum and write `x = q * s + r` with `0 ≤ r < s`. Append the ordinary
decimal digits of `r` to `q`, in that order. A zero remainder appends one zero, as in the orbit
starting at 10. `Nat.digits` lists the digits in reverse order, which preserves their sum and
length. The Lean functions are total on naturals and the conjecture quantifies over `0 < x`.

`orbit x 0` is `x`, and each successor index applies the rule once. A fixed point is a value
equal to its next iterate. A052224 is cited for the first fixed points. We read “grow forever”
as tending to infinity: for each bound, all sufficiently late iterates exceed it. For the
example starting at 10 the digit sum stays 1, so each step appends another zero.

The sequence A316678 has offset `1,1`. Its index `n ≥ 1` asks for the least positive starting
value whose first equality of consecutive terms is between orbit indices `n - 1` and `n`.
The first such entry is `a(1) = 19`, so the first term exceeding 1 also has index 1. For example,
`a(2) = 31` counts the step from 73 to itself after the step from 31 to 73. These indices describe
the tabulation, while the conjecture ranges over all positive starting values. The entry gives
one conjecture.
-/

namespace OMA.S_oeis_a316678

/-- The quotient of `x` by its digit sum, followed by the remainder in decimal. -/
def step (x : ℕ) : ℕ :=
  let s := (Nat.digits 10 x).sum
  let q := x / s
  let r := x % s
  q * 10 ^ max 1 (Nat.digits 10 r).length + r

/-- The value after `k` applications of `step`, beginning at `x`. -/
def orbit (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => step (orbit x k)

/-- Every positive starting value reaches a fixed point or tends to infinity. -/
theorem main : ∀ x : ℕ, 0 < x →
    (∃ k : ℕ, step (orbit x k) = orbit x k) ∨
    (∀ bound : ℕ, ∃ N : ℕ, ∀ k ≥ N, bound < orbit x k) := by
  sorry

end OMA.S_oeis_a316678
