import Mathlib

/-!
# Ratio of circumscribed and inscribed (n-1)-gons

Source: https://mathoverflow.net/questions/86876
Credit: @journeyseeker29-dotcom

Let `P` be a convex polygon with `n` vertices, `P⁺` a minimum-area polygon with `n - 1` vertices
circumscribing `P`, and `P⁻` a maximum-area polygon with `n - 1` vertices inscribed in `P`. The
question asks for the maximum of `area(P⁺) / area(P⁻)` over all convex `n`-gons, `n ≥ 4`. For `n = 4`
an `a × b` rectangle gives the ratio `(2ab)/(ab/2) = 4`, and the asker suggests: "perhaps this is the
worst ratio over all `n`". We state that conjecture: the ratio never exceeds `4`.

Reading choices:
* The plane is `EuclideanSpace ℝ (Fin 2)`, area is Lebesgue measure. A convex polygon with `n`
  vertices is given by `n` distinct points in convex position (no point lies in the convex hull of
  the others); the polygon is their convex hull.
* A polygon with `n - 1` vertices is the convex hull of `n - 1` points; degenerate configurations are
  allowed, which does not change the optimal areas (they are limits of nondegenerate ones).
* The optimal areas are attained (compactness), so `area(P⁺) ≤ 4 · area(P⁻)` is stated as: some
  circumscribing `(n-1)`-gon has area at most `4` times the area of some inscribed `(n-1)`-gon.
-/

namespace OMA.S_mo_86876

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Area (Lebesgue measure) of a planar set, as a real number. -/
noncomputable def area (S : Set Plane) : ℝ := (volume S).toReal

/-- `v` lists the vertices of a convex polygon: distinct points in convex position. -/
def IsConvexPolygon {n : ℕ} (v : Fin n → Plane) : Prop :=
  Function.Injective v ∧ ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})

/-- Conjecture: for every convex `n`-gon `P` with `n ≥ 4`, the minimum area of a circumscribing
`(n-1)`-gon is at most `4` times the maximum area of an inscribed `(n-1)`-gon. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∀ v : Fin n → Plane, IsConvexPolygon v →
    ∃ u w : Fin (n - 1) → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      area (convexHull ℝ (Set.range u)) ≤ 4 * area (convexHull ℝ (Set.range w)) := by
  sorry

end OMA.S_mo_86876
