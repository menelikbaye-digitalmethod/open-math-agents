import Mathlib

/-!
# OEIS A210484: ordered areas of primitive integer Soddyian triangles

Source: https://oeis.org/A210484
Credit: Sudharsan Rajendiran

A Soddyian triangle is a triangle whose outer Soddy circle has degenerated into a straight line:
with sides `a ≤ b ≤ c` and semiperimeter `s`, `1/sqrt(s-c) = 1/sqrt(s-a) + 1/sqrt(s-b)`.
A210484 lists the areas of the primitive integer Soddyian triangles in increasing order
(`12, 252, 1872, 8400, 17100, ...`). Frank M. Jackson conjectured that `a(n)` has no
multiplicities (checked to `a(21886129)`), i.e. distinct primitive integer Soddyian triangles
have distinct areas.

Conventions: a primitive integer triangle is a triple of positive integers `a ≤ b ≤ c` with
`c < a + b` (nondegenerate) and `gcd(a, b, c) = 1`. The area is given by Heron's formula
`sqrt(s (s-a) (s-b) (s-c))`. The conjecture is stated as injectivity of the area on primitive
integer Soddyian triangles (sides listed in increasing order). A brute-force search over sides
below 400 finds exactly the triangles `(5,5,8), (13,40,45), (25,153,160), (136,261,325)` with areas
`12, 252, 1872, 17100`, consistent with the data.
-/

namespace OMA.S_oeis_a210484

/-- The semiperimeter of the triangle with sides `a, b, c`. -/
noncomputable def semi (a b c : ℕ) : ℝ := ((a : ℝ) + b + c) / 2

/-- The area of the triangle with sides `a, b, c` by Heron's formula. -/
noncomputable def area (a b c : ℕ) : ℝ :=
  Real.sqrt (semi a b c * (semi a b c - a) * (semi a b c - b) * (semi a b c - c))

/-- `(a, b, c)` with `a ≤ b ≤ c` is a primitive integer Soddyian triangle. -/
def IsPrimSoddyian (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧
    1 / Real.sqrt (semi a b c - c) =
      1 / Real.sqrt (semi a b c - a) + 1 / Real.sqrt (semi a b c - b)

theorem main : ∀ a b c a' b' c' : ℕ, IsPrimSoddyian a b c → IsPrimSoddyian a' b' c' →
    area a b c = area a' b' c' → a = a' ∧ b = b' ∧ c = c' := by
  sorry

end OMA.S_oeis_a210484
