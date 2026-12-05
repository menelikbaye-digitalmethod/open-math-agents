import Mathlib

/-!
# Basic question about discrete minimal surfaces

Source: https://mathoverflow.net/questions/215848
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `P` be a convex polygon in `ℝ²` with `n > 3` vertices `v₁, …, vₙ`, let `x` be a point in the
interior of `P`, and prescribe heights `uᵢ` at the vertices such that the lifted points
`(vᵢ, uᵢ) ∈ ℝ³` are not coplanar. Give `x` a height `h` and let `u` be the piecewise linear function
with these values on the triangulation of `P` into the fan of triangles `x vᵢ vᵢ₊₁`. (In a comment
the asker restates the problem as a 2D triangulation of the convex polygon with one interior
point.) The source asks for which `h` the graph of `u` over `P` has minimal area, and how the
solution relates to the geometric median of the lifted vertices `(vᵢ, uᵢ)`. The asker's comment
says that this relation is the main question.

`main` states the relation one would conjecture, in its weakest form: if a geometric median of
the lifted vertices lies directly above `x`, at some height `h₀`, then for every area-minimizing
height `h` the point `(x, h)` is a geometric median too. Each stronger reading of the guess that
the optimal point is the geometric median implies `main`:
* the optimal point `(x, h)` is always a geometric median of the lifted vertices;
* `(x, h)` minimizes the sum of distances to the lifted vertices among the points above `x` (the
  median constrained to the vertical line through `x`). When a geometric median lies on that line,
  such a constrained minimizer attains the global minimum, so it is a geometric median.
A counterexample to `main` therefore refutes all of these readings. The first ask (a formula or
characterization of the optimal height) is not part of `main`. Other triangulations of `P` with the
single interior vertex `x` are not considered: the claim for every such triangulation implies the
claim for the fan, so stating it for the fan only weakens `main`.

Conventions.
* `ℝ²` and `ℝ³` are `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, and `lift p h` is
  the point `(p 0, p 1, h)` of `ℝ³`.
* The vertices are `v : Fin n → ℝ²`, listed counterclockwise, and `v (finRotate n i)` is the
  vertex after `v i` (indices mod `n`). `IsConvexPolygon n v` says that every other vertex lies
  strictly to the left of each directed edge from `v i` to the next vertex. This holds exactly when
  `v` lists, counterclockwise, the `n` vertices of a convex polygon (no three of them collinear).
  Every convex polygon can be listed so. The polygon is `P = convexHull ℝ (Set.range v)`.
* On the triangle `x vᵢ vᵢ₊₁` the function `u` is affine, so its graph there is the convex hull of
  the three lifted corners. The graph of `u` over `P` is the union of these `n` lifted triangles
  (`fanGraph`), and its area is `μHE[2]`, the 2-dimensional Hausdorff measure normalized to agree
  with Lebesgue measure on planes, with values in `ℝ≥0∞`.
* A geometric median of points `V i` is a point `q` of `ℝ³` minimizing `∑ i, dist q (V i)` over
  all of `ℝ³`.
-/

namespace OMA.S_mo_215848

open MeasureTheory
open scoped ENNReal

/-- The point `(p 0, p 1, h)` of `ℝ³` above `p ∈ ℝ²` at height `h`. -/
noncomputable def lift (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, h]

/-- Twice the signed area of the planar triangle `a b c`, positive when `a b c` is counterclockwise. -/
def orient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- `v` lists, counterclockwise, the vertices of a convex polygon: every other vertex lies strictly
to the left of each directed edge from `v i` to `v (finRotate n i)`. -/
def IsConvexPolygon (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → 0 < orient (v i) (v (finRotate n i)) (v j)

/-- The graph over the polygon of the piecewise linear function with values `u i` at `v i` and `h`
at `x`, affine on each triangle of the fan triangulation from `x`: the union of the lifted
triangles. -/
def fanGraph (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) (u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin n, convexHull ℝ
    {lift x h, lift (v i) (u i), lift (v (finRotate n i)) (u (finRotate n i))}

/-- The area of that graph: its 2-dimensional Euclidean Hausdorff measure. -/
noncomputable def fanArea (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) (u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ≥0∞ :=
  μHE[2] (fanGraph n v u x h)

/-- `q` is a geometric median of the points `V i`: it minimizes the sum of distances to them. -/
def IsGeometricMedian {n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ q' : EuclideanSpace ℝ (Fin 3), ∑ i, dist q (V i) ≤ ∑ i, dist q' (V i)

/-- If a geometric median of the lifted vertices lies above `x`, then every area-minimizing height
`h` of `x` makes `(x, h)` a geometric median of the lifted vertices. -/
theorem main :
    ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)) (u : Fin n → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      3 < n → IsConvexPolygon n v → x ∈ interior (convexHull ℝ (Set.range v)) →
      ¬ Coplanar ℝ (Set.range fun i => lift (v i) (u i)) →
      (∃ h₀ : ℝ, IsGeometricMedian (fun i => lift (v i) (u i)) (lift x h₀)) →
      ∀ h : ℝ, (∀ h' : ℝ, fanArea n v u x h ≤ fanArea n v u x h') →
        IsGeometricMedian (fun i => lift (v i) (u i)) (lift x h) := by
  sorry

end OMA.S_mo_215848
