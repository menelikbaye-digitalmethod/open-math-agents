import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Basic

/-!
# On `a + b + c = abc = n`, elliptic curves, and solvable Galois groups

Source: https://mathoverflow.net/questions/214586 (2015).
Credit: @yhay81

Solving `a + b + c = abc = 6` in the rationals leads to the quartic curve
`-24a + 36a² - 12a³ + a⁴ = z²`. The question says: "It can be shown that if `a` is a solution,
then so is the transformation"
`f(a) = -54a(-6 + 12a - 6a² + a³)² / (-216 + 1296a² - 2160a³ + 1296a⁴ - 108a⁵ - 234a⁶ + 108a⁷ - 18a⁸ + a⁹)`.

Stated here: that claim over `ℚ`: if `a, z ∈ ℚ` satisfy `z² = Q(a)`, where
`Q(a) = -24a + 36a² - 12a³ + a⁴`, and the denominator of `f(a)` is nonzero, then `Q(f(a))` is
again the square of a rational number.

Not stated here: the general-`n` transformation, the solvability of the Galois group of the
nonic, and Questions 1 and 2.
-/

namespace OMA.S_mo_214586

/-- `Q(a) = -24a + 36a² - 12a³ + a⁴`. -/
def Q (a : ℚ) : ℚ := -24 * a + 36 * a ^ 2 - 12 * a ^ 3 + a ^ 4

/-- The numerator of `f(a)`. -/
def N (a : ℚ) : ℚ := -54 * a * (-6 + 12 * a - 6 * a ^ 2 + a ^ 3) ^ 2

/-- The denominator of `f(a)`. -/
def D (a : ℚ) : ℚ :=
  -216 + 1296 * a ^ 2 - 2160 * a ^ 3 + 1296 * a ^ 4 - 108 * a ^ 5 - 234 * a ^ 6 + 108 * a ^ 7 -
    18 * a ^ 8 + a ^ 9

/-- If `(a, z)` is a rational point of `z² = Q(a)` and `D(a) ≠ 0`, then `f(a) = N(a)/D(a)` is
again the `a`-coordinate of a rational point. -/
theorem main : ∀ a z : ℚ, D a ≠ 0 → z ^ 2 = Q a → ∃ w : ℚ, w ^ 2 = Q (N a / D a) := by
  sorry

end OMA.S_mo_214586
