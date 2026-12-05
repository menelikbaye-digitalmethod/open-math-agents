import Mathlib

/-!
# Smallest convex region whose minimal enclosing triangle is a given triangle

Source: https://mathoverflow.net/questions/345681
Credit: @t1c1

Second question: for a triangle T, find the convex C of smallest area inside T such that T is a
smallest-area triangle containing C. The asker guesses that C is an ellipse. An ellipse E has
minimal enclosing triangles of area 3 sqrt 3 |E| / pi, so the guess makes the minimum equal to
pi |T| / (3 sqrt 3). main states that bound: every such C has area at least pi |T| / (3 sqrt 3).
Conventions: points lie in the plane as pairs of reals, a triangle is the set of convex
combinations of its three vertices, its area is half the absolute determinant, and the area of C
is Lebesgue measure.
-/

namespace OMA.S_mo_345681

/-- The area of the triangle with vertices `a b c`: half the absolute value of the determinant. -/
noncomputable def triArea (a b c : ℝ × ℝ) : ℝ :=
  |(b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)| / 2

/-- The closed triangle with vertices `a b c`, as the set of convex combinations. -/
def tri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ x = u • a + v • b + w • c}

/-- The triangle `tri a b c` contains `C` and has the smallest area among all triangles
containing `C`. -/
def IsMinTriangle (C : Set (ℝ × ℝ)) (a b c : ℝ × ℝ) : Prop :=
  C ⊆ tri a b c ∧ ∀ a' b' c' : ℝ × ℝ, C ⊆ tri a' b' c' → triArea a b c ≤ triArea a' b' c'

theorem main : ∀ a b c : ℝ × ℝ, 0 < triArea a b c →
    ∀ C : Set (ℝ × ℝ), Convex ℝ C → IsCompact C → (interior C).Nonempty →
      IsMinTriangle C a b c →
      Real.pi / (3 * Real.sqrt 3) * triArea a b c ≤ (MeasureTheory.volume C).toReal := by
  sorry

end OMA.S_mo_345681
