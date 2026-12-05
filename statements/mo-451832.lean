import Mathlib

/-!
# Least-area and least-perimeter convex m-gons containing a convex n-gon

Source: https://mathoverflow.net/questions/451832
Credit: @MBMMurad

The question: "Given a convex n-gon region P, and an m < n, will the least area convex m-gon Q
that contains P be such that an edge of Q contains an edge of P (in other words Q cannot be such
that P touches it only at isolated points)? [...] Same question as above with 'perimeter'
replacing 'area'." No answer has been posted, and the comments do not settle it.

Formalization notes:
* The plane is `EuclideanSpace ℝ (Fin 2)`. A convex `k`-gon is the convex hull of `k` points in
  convex position: no point lies in the convex hull of the others (this forces the points to be
  distinct and, for `k ≥ 3`, not all collinear).
* Area is Lebesgue measure. Perimeter is the 1-dimensional Hausdorff measure of the boundary,
  which for a convex polygon is the sum of its side lengths.
* For convex polygons `P ⊆ Q`, "an edge of Q contains an edge of P" is stated as: the boundaries
  of `P` and `Q` share a segment of positive length. Such a segment lies in a side of `Q`, so the
  side of `P` through it lies on the same supporting line of `Q`, hence inside that side of `Q`;
  conversely a side of `P` inside a side of `Q` is such a segment.
* `m ≥ 3` is assumed (a convex `m`-gon with `m ≤ 2` contains no convex `n`-gon). "The least area
  convex m-gon that contains P" is read as any convex `m`-gon of least area among those containing
  `P`. `main` is the affirmative answer to both questions (area, then perimeter); a disproof
  exhibits a counterexample to either.
-/

namespace OMA.S_mo_451832

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `Q` is a convex `k`-gon: the convex hull of `k` points in convex position. -/
def IsConvexPolygon (k : ℕ) (Q : Set Plane) : Prop :=
  ∃ v : Fin k → Plane, (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
    Q = convexHull ℝ (Set.range v)

/-- The perimeter: the 1-dimensional Hausdorff measure of the boundary. -/
noncomputable def perimeter (Q : Set Plane) : ENNReal :=
  Measure.hausdorffMeasure 1 (frontier Q)

/-- The boundaries of `P` and `Q` share a segment of positive length. -/
def SharesEdge (P Q : Set Plane) : Prop :=
  ∃ a b : Plane, a ≠ b ∧ segment ℝ a b ⊆ frontier P ∩ frontier Q

/-- A least-area, and a least-perimeter, convex `m`-gon containing a convex `n`-gon `P`
(`3 ≤ m < n`) has a side containing a side of `P`. -/
theorem main :
    (∀ m n : ℕ, 3 ≤ m → m < n → ∀ P Q : Set Plane, IsConvexPolygon n P →
      IsConvexPolygon m Q → P ⊆ Q →
      (∀ Q' : Set Plane, IsConvexPolygon m Q' → P ⊆ Q' → volume Q ≤ volume Q') →
      SharesEdge P Q) ∧
    (∀ m n : ℕ, 3 ≤ m → m < n → ∀ P Q : Set Plane, IsConvexPolygon n P →
      IsConvexPolygon m Q → P ⊆ Q →
      (∀ Q' : Set Plane, IsConvexPolygon m Q' → P ⊆ Q' → perimeter Q ≤ perimeter Q') →
      SharesEdge P Q) := by
  sorry

end OMA.S_mo_451832
