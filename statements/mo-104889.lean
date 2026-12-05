import Mathlib

/-!
# Two polynomial families representing 6n + 1 and 6n - 3 by 4x^2 + 2xy + 7y^2 - z^3

Question: which integers are represented by the form 4 x^2 + 2 x y + 7 y^2 - z^3 (the asker
conjectures: everything except the numbers +-2 m^3, +-32 m^3 with certain factorizations)? As
evidence the asker lists polynomial identities, among them the two families
(x, y, z) = (4n^3 - 18n^2 + 3n - 21, -16n^3 - 18n + 1, 12n^2 + 12), giving 6n + 1, and
(x, y, z) = (4n^3 - 42n^2 - 73n - 359, -16n^3 - 48n^2 - 146n - 111, 12n^2 + 24n + 88),
giving 6n - 3.

Formalized here: exactly these two displayed identities, for every integer n. The conjecture on
which integers are represented is NOT formalized.

Source: https://mathoverflow.net/questions/104889
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_104889

/-- The quadratic form-minus-cube `4 x^2 + 2 x y + 7 y^2 - z^3`. -/
def Q (x y z : ℤ) : ℤ := 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2 - z ^ 3

theorem main : ∀ n : ℤ,
    Q (4 * n ^ 3 - 18 * n ^ 2 + 3 * n - 21) (-16 * n ^ 3 - 18 * n + 1) (12 * n ^ 2 + 12)
      = 6 * n + 1 ∧
    Q (4 * n ^ 3 - 42 * n ^ 2 - 73 * n - 359) (-16 * n ^ 3 - 48 * n ^ 2 - 146 * n - 111)
      (12 * n ^ 2 + 24 * n + 88) = 6 * n - 3 := by sorry

end OMA.S_mo_104889
