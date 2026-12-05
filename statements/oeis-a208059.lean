import Mathlib

/-!
# OEIS A208059: subtracting the digit trail of the sequence always reaches zero

Source: https://oeis.org/A208059
Credit: Sudharsan Rajendiran

Start with `n` and successively subtract each digit of the resulting sequence, the digits of a
negative term being the negatives of that term's digits; A208059(n) is the number of steps needed to
get to the first zero (offset 0). For example, from `12` the terms are `12, 11, 9, 8, 7, -2, -10,
-17, ...`, obtained by subtracting the digit trail `1, 2, 1, 1, 9, 8, 7, -2, ...` read off the terms
themselves. N. J. A. Sloane remarks (Jun 01 2012) that it is only a conjecture that for any starting
value `n` we always reach a `0`, i.e. that A208059(n) is defined for every `n`. We state exactly this:
for every `n ≥ 0` some term of the process started at `n` is `0`.

Conventions: the process is modeled by a state `(x, q)` where `x : ℤ` is the current term and `q` is
the queue of digits of the trail not yet used. Initially `x = n` and `q` is the signed digit list of
`n`. One step pops the first digit `d` of `q`, replaces `x` by `y = x - d`, and appends the signed
digits of `y` to `q`. The signed digit list of `x` is its usual decimal digits, most significant
first, each multiplied by the sign of `x`, with `0` having the single digit `0` (so `-107` gives
`-1, 0, -7`). The queue is never empty, since every term contributes at least one digit; the case of
an empty queue is unreachable and leaves the state unchanged. The number of steps to the first zero
is the least `k` with `(state n k).1 = 0`, so the conjecture is that such a `k` exists.
-/

namespace OMA.S_oeis_a208059

/-- The signed decimal digits of `x`, most significant first (`[0]` for `x = 0`). -/
def sdigits (x : ℤ) : List ℤ :=
  if x = 0 then [0] else ((Nat.digits 10 x.natAbs).reverse.map fun d => (d : ℤ) * Int.sign x)

/-- One step of the process: subtract the next digit of the trail and append the digits of the
new term to the trail. -/
def step : ℤ × List ℤ → ℤ × List ℤ
  | (x, []) => (x, [])
  | (x, d :: q) => (x - d, q ++ sdigits (x - d))

/-- The state after `k` steps of the process started at `n`: the current term and the queue of
unused trail digits. -/
def state (n : ℕ) (k : ℕ) : ℤ × List ℤ := step^[k] ((n : ℤ), sdigits n)

/-- Conjecture: for every starting value `n`, the process eventually reaches `0`. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, (state n k).1 = 0 := by
  sorry

end OMA.S_oeis_a208059
