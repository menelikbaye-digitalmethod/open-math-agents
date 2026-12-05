import Mathlib

/-!
# A338545: numbers that escape to infinity under the reverse-and-add algorithm

Source: https://oeis.org/A338545

OEIS name: numbers that escape to infinity when applying this algorithm: if `x_i <= rev(x_i)`
then `x_(i+1) = rev(x_i) - x_i`, else `x_(i+1) = rev(x_i) + x_i`, where `rev` is the reversal of
the decimal expansion of `x` with leading zeros dropped (so `rev 10 = 1`, `rev 0 = 0`).

`rev` is computed as `Nat.ofDigits 10 (Nat.digits 10 n).reverse`: both `Nat.digits` and
`Nat.ofDigits` use the little-endian convention, so reversing the digit list before reading it
back with `Nat.ofDigits` reverses the decimal expansion, and leading zeros of the reversal are
dropped automatically since `Nat.digits` lists no trailing zero.

Claim (OEIS comment; verified there for all numbers up to one million, no proof known): every
positive integer either collapses to 0 - its orbit reaches 0, which happens exactly when the
orbit meets a palindrome, because then `rev x - x = 0` - or its orbit is unbounded, i.e. it
escapes to infinity. Equivalently: no orbit stays bounded forever without reaching 0, so the
fixed point 0 is the only periodic orbit.

The comments describe the unbounded orbits as falling onto finitely many repetitive patterns
that grow by an order of magnitude every three steps (six of them among the first million
numbers); that description is a remark and is not part of the statement below. They also record
that the escaping numbers are 1.78 percent of those below 10^4, 21.88 percent below 10^5 and
51.02 percent below 10^6, the rest collapsing to 0.

Checked out of band against the entry and its b-file with two independent computations (Python
and `#eval` on these definitions): the orbit of 137 is 137, 594, 1089, 8712, 10890, 20691, 40293,
79497, 0, the numbers below 10^5 with unbounded orbits begin 3763, 3853, 3943, 3973, 4492, 4582,
4672, 4762, 4792, 4852, 4882, 4942, 4972, 5194, 5284, 5374, 5464, 5491, 5554, 5581, 5644, 5671,
5734, 5761, 5791, 5824, 5851, 5881, 5914, 5941, 5971, 5993, 6193, 6283, 6373, 6426, 6463, 6490,
6516, 6553, matching the b-file term by term, exactly 21880 of the first 100000 numbers escape,
and none of them enters a cycle.
-/

namespace OMA.S_oeis_a338545

/-- Decimal reversal of `n`, with leading zeros dropped. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One step of the algorithm of A338545. -/
def step (x : ℕ) : ℕ := if x ≤ rev x then rev x - x else rev x + x

/-- The orbit of `n` under `step`, with `orbit n 0 = n`. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => step (orbit n i)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ i : ℕ, orbit n i = 0) ∨ (∀ B : ℕ, ∃ i : ℕ, B < orbit n i) := by
  sorry

end OMA.S_oeis_a338545
