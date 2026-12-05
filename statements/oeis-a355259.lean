import Mathlib

/-!
# A355259: Lagrange interpolating polynomials of the columns of A355257

Source: https://oeis.org/A355259
Credit: @marcusbuffett

A355259 is the triangle whose row k lists the coefficients (by ascending powers) of the polynomial
that interpolates the points (n, A355257(n, k+1)) for n = 0..k. Conjecture from Mélika Tebni,
recorded in A355259: these polynomials generate column k + 1 of A355257, i.e. the interpolating
polynomial of degree <= k evaluates to A355257(n, k+1) for every n >= 0. This file states that
conjecture.

The array follows the merged statement of the companion entry https://oeis.org/A355257, where the
same conjecture is recorded (as its third part):
`A(n, k) = k! * [x^k] log((1 - x) / (1 - 2*x)) / (1 - x)^n`
`= Sum_{j=1..k} (k! / j) * (2^j - 1) * C(n + k - j - 1, k - j)`.
The interpolating polynomial is `Lagrange.interpolate` over the nodes `0, ..., k` in `ℚ`.
-/

namespace OMA.S_oeis_a355259

/-- `A(n, k) = Sum_{j=1..k} (k! / j) * (2^j - 1) * C(n + k - j - 1, k - j)`. -/
def A (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, (k.factorial / j) * (2 ^ j - 1) * Nat.choose (n + k - j - 1) (k - j)

/-- The interpolating polynomial through `(m, A(m, k + 1))`, `m = 0..k`, generates column `k + 1`. -/
theorem main :
    ∀ k : ℕ, ∀ n : ℕ,
      (Lagrange.interpolate (Finset.range (k + 1)) (Nat.cast (R := ℚ))
        (fun m => (A m (k + 1) : ℚ))).eval (n : ℚ) = (A n (k + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a355259
