import Mathlib

/-!
# Moment of Inertia of a Polygon

Source: https://mathoverflow.net/questions/122273
Credit: @thomasfredrickson

The poster cuts a flat polygon into triangles with one vertex at the point of rotation `O` (the
origin) and asks for the moment of inertia of the triangle `O P₁ P₂` about the axis through `O`
perpendicular to the plane, with constant density `1`:
`I = ∫∫_T r(x, y)² dx dy`. Their own computation gave `(|P₁|² + |P₂|² + P₁ × P₂) / 12`, which
fails their check on a square (they get `2` instead of `8/3`), and they ask where the mistake is.
This file states the correct value of that integral:
`I = |P₁ × P₂| / 12 * (|P₁|² + P₁ · P₂ + |P₂|²)`,
where `P₁ × P₂ = P₁.1 * P₂.2 - P₁.2 * P₂.1` is the planar cross product (twice the signed area).
(For the square with vertices `(±1, ±1)` each of the four triangles gives `2/3`, total `8/3`.)

Formalization notes.
* The plane is `ℝ × ℝ` with its Lebesgue measure `volume` (the product of Lebesgue measures),
  points are `x = (x.1, x.2)`, and `r² = x.1 ^ 2 + x.2 ^ 2` is the squared Euclidean distance
  to the origin.
* `triangle P₁ P₂` is the closed solid triangle with vertices `0`, `P₁`, `P₂`, i.e. the set of
  points `s • P₁ + t • P₂` with `s, t ≥ 0`, `s + t ≤ 1` (the convex hull of `{0, P₁, P₂}`).
* `P₁`, `P₂` are arbitrary; the poster's normalizations (counterclockwise order, `P₁` rotated to
  a coordinate axis) are without loss of generality, and the absolute value covers both
  orientations. Degenerate triangles give `0` on both sides.
-/

namespace OMA.S_mo_122273

open MeasureTheory

/-- The solid triangle with vertices `0`, `P₁`, `P₂` in the plane `ℝ × ℝ`. -/
def triangle (P₁ P₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = s • P₁ + t • P₂}

theorem main : ∀ P₁ P₂ : ℝ × ℝ,
    ∫ x in triangle P₁ P₂, (x.1 ^ 2 + x.2 ^ 2) =
      |P₁.1 * P₂.2 - P₁.2 * P₂.1| / 12 *
        ((P₁.1 ^ 2 + P₁.2 ^ 2) + (P₁.1 * P₂.1 + P₁.2 * P₂.2) + (P₂.1 ^ 2 + P₂.2 ^ 2)) := by
  sorry

end OMA.S_mo_122273
