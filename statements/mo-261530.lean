import Mathlib

/-!
# The faces of a Farey diagram are triangles or quadrangles

Source: https://mathoverflow.net/questions/261530
-- Credit: @max-otc

A Farey line of order `(m, n)` is a line `u x + v y + w = 0` with `u, v, w ∈ ℤ`,
`-m ≤ u ≤ m`, `-n ≤ v ≤ n`, which meets the border of `[0,1]^2` in at least two points.
A Farey diagram of order `(m, n)` is the planar graph whose vertices are the intersection
points of Farey lines in `[0,1]^2` and whose edges are the segments of the Farey lines
joining consecutive vertices.

The question asks for the asymptotic number of faces, which is not a precise claim. It also
observes that all faces of a Farey diagram appear to be triangles or quadrangles. This file
states that observation for every order `(m, n)`.

Conventions: `(u, v) ≠ (0, 0)` so that the equation defines a line. The faces are the connected
components of the open unit square minus the union of all Farey lines of order `(m, n)`. Each
face is a convex polygon, and its number of vertices is the number of extreme points of its
closure. The claim is that this number is `3` or `4`.
-/

namespace OMA.S_mo_261530

/-- The border of the unit square `[0,1]^2`. -/
def border : Set (ℝ × ℝ) := frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

/-- `L` is a Farey line of order `(m, n)`. -/
def IsFareyLine (m n : ℕ) (L : Set (ℝ × ℝ)) : Prop :=
  ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |u| ≤ (m : ℤ) ∧ |v| ≤ (n : ℤ) ∧
    L = {p : ℝ × ℝ | (u : ℝ) * p.1 + (v : ℝ) * p.2 + (w : ℝ) = 0} ∧
    2 ≤ (L ∩ border).encard

/-- The open unit square with all Farey lines of order `(m, n)` removed;
its connected components are the faces of the Farey diagram. -/
def faceRegion (m n : ℕ) : Set (ℝ × ℝ) :=
  (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) \ ⋃ (L : Set (ℝ × ℝ)) (_ : IsFareyLine m n L), L

theorem main : ∀ m n : ℕ, ∀ p ∈ faceRegion m n,
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 3 ∨
    (Set.extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 4 := by
  sorry

end OMA.S_mo_261530
