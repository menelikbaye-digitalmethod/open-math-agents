import Mathlib

/-!
# A120062: Number of triangles with integer sides a <= b <= c having integer inradius n.

Source: https://oeis.org/A120062
Credit: @Squee451

Conjecture (in the entry's comments): It is conjectured that the longest possible side c of a
triangle with integer sides and inradius n is given by A057721(n) = n^4 + 3*n^2 + 1.
(A057721: 5, 29, 109, 305, ... for n = 1, 2, 3, 4. For n = 1 the only triangle is (3, 4, 5).)

Conventions.
* A triangle with sides `a ≤ b ≤ c` is nondegenerate: `0 < a` and `c < a + b`.
* Its inradius is `r` exactly when `area = r * s` with `s = (a+b+c)/2`; by Heron's formula
  `area^2 = s (s-a) (s-b) (s-c)` this is `r^2 * s = (s-a) (s-b) (s-c)`, and multiplying by 8 gives
  the integer equation used here:
  `(b + c - a) * (a + c - b) * (a + b - c) = 4 * r^2 * (a + b + c)`.
  (For (3, 4, 5): `6 * 4 * 2 = 48 = 4 * 1 * 12`.)
* The statement has both halves of "the longest possible side is n^4 + 3n^2 + 1": a triangle with
  inradius `n` and longest side `n^4 + 3n^2 + 1` exists, and no triangle with inradius `n` has a
  longer side. The first half is the remark of David W. Wilson in the entry (the triangle
  `(n^2 + 2, n^4 + 2n^2 + 1, n^4 + 3n^2 + 1)`); the second half is the conjecture proper.
-/

namespace OMA.S_oeis_a120062

/-- `a ≤ b ≤ c` are the sides of a nondegenerate triangle with inradius `r`. -/
def HasInradius (r a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
    ((b : ℤ) + c - a) * ((a : ℤ) + c - b) * ((a : ℤ) + b - c) = 4 * (r : ℤ) ^ 2 * ((a : ℤ) + b + c)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ a b : ℕ, HasInradius n a b (n ^ 4 + 3 * n ^ 2 + 1)) ∧
    ∀ a b c : ℕ, HasInradius n a b c → c ≤ n ^ 4 + 3 * n ^ 2 + 1 := by
  sorry

end OMA.S_oeis_a120062
