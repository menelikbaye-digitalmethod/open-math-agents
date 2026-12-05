import Mathlib

/-!
# OEIS A224165: reduced complex Collatz function started at 3 + (2n-1)i

Source: https://oeis.org/A224165
Credit: Sudharsan Rajendiran

The complex Collatz function takes `z` to `3iz + (1+i)`; in the reduced version the real part
of the result is then divided by `2` until it is odd, and likewise the imaginary part. A224165(n)
is the number of terms of the trajectory of `3 + (2n-1)i` up to hitting `1 + i`, or `0` if this
never happens. The entry (Jon Perry, 2013) conjectures that the set of `n` with `a(n) = 0`
is infinite and the same as the corresponding set for A224067 (the same function started at
`1 + (2n-1)i`).

Conventions: a Gaussian integer `x + yi` is the pair `(x, y) : ℤ × ℤ`, so
`3i(x + yi) + (1 + i) = (1 - 3y) + (3x + 1)i`. The odd part of a nonzero integer `x` is
`x / 2 ^ padicValInt 2 x` (all parts that occur are nonzero). `zeroSet s` is the set of `n ≥ 1`
whose trajectory from `s + (2n-1)i` never hits `1 + i` (time `0` included), i.e. the zero set of
A224165 for `s = 3` and of A224067 for `s = 1`. The statement is the conjunction of both claims.
-/

namespace OMA.S_oeis_a224165

/-- The odd part of a nonzero integer. -/
def oddPart (x : ℤ) : ℤ := x / 2 ^ padicValInt 2 x

/-- The reduced complex Collatz function on `x + yi`, encoded as `(x, y)`. -/
def g (p : ℤ × ℤ) : ℤ × ℤ := (oddPart (1 - 3 * p.2), oddPart (3 * p.1 + 1))

/-- The set of `n ≥ 1` such that the trajectory of `s + (2n-1)i` never hits `1 + i`. -/
def zeroSet (s : ℤ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∀ k : ℕ, g^[k] (s, 2 * (n : ℤ) - 1) ≠ (1, 1)}

/-- The zero set of A224165 is infinite and equals the zero set of A224067. -/
theorem main : (zeroSet 3).Infinite ∧ zeroSet 3 = zeroSet 1 := by
  sorry

end OMA.S_oeis_a224165
