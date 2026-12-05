import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Infinitude of points on a rank 1 elliptic curve satisfying a "geometric" condition

Source: https://mathoverflow.net/questions/495186
Credit: @yhay81

The source considers triangles `ABC` with integer side lengths `a = BC`, `b = CA`, `c = AB`,
obtuse at `C`, such that the altitude `h` from `A` to the line `BC` satisfies `h / a = 10/3`,
and states: "It is possible to compute by hand the existence of the smallest triangle, which
is `(6, 25, 29)`." That claim is stated here, with "smallest" read as smallest side `a`:
`(6, 25, 29)` is such a triangle, every such triangle has `a ≥ 6`, and the only one with
`a = 6` is `(6, 25, 29)`.

The conditions are written with integers only: `a, b, c ≥ 1`; `c < a + b` (with the obtuse
angle at `C`, `c` is the longest side, so this is the triangle inequality); `c² > a² + b²` (the
angle at `C` is obtuse); and `h / a = 10/3`. Since the area is `a h / 2` and
`16 · area² = 4a²b² - (c² - a² - b²)²`, the last condition is
`9 (4a²b² - (c² - a² - b²)²) = 400 a⁴`.

Not stated here: the further, non-similar triangles obtained from the elliptic curve, and the
source's question about infinitely many such points.
-/

namespace OMA.S_mo_495186

/-- `(a, b, c)` are the integer sides of a triangle obtuse at `C` with `h / a = 10/3`. -/
def Good (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a ^ 2 + b ^ 2 < c ^ 2 ∧
    9 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2) = 400 * (a : ℤ) ^ 4

/-- The smallest such triangle is `(6, 25, 29)`. -/
theorem main :
    Good 6 25 29 ∧ (∀ a b c, Good a b c → 6 ≤ a) ∧ (∀ b c, Good 6 b c → b = 25 ∧ c = 29) := by
  sorry

end OMA.S_mo_495186
