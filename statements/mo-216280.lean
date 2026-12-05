import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# "Spherelike" embedding for smooth Fano polytope

Source: https://mathoverflow.net/questions/216280.
Credit: @yhay81

A full-dimensional convex lattice polytope `P ⊂ ℝⁿ` containing the origin is a smooth Fano
polytope when the vertices of every facet form a `ℤ`-basis of `ℤⁿ`. The question calls `P`
sphere-like when, for each face `F` of dimension `1 ≤ k ≤ n - 1`, the perpendicular foot from `0`
to the affine hull of `F` (the point of the affine hull closest to `0`) lies in `F`, and asks
whether every smooth Fano polytope has an `SL(n, ℤ)`-image that is sphere-like.

Stated here: the example given in the question, in the plane `ℝ²` (where the faces in question
are the edges, and the facets are the edges too).

* `P = conv{(1,0), (0,1), (-1,-1)}` is sphere-like: for each of its three edges `[A, B]`, some
  point `A + t (B - A)` with `0 ≤ t ≤ 1` is a closest point to `0` on the line `AB`;
* `P' = conv{(1,2), (0,1), (-1,-3)}` is not: no point of the segment `[(1,2), (0,1)]` is a
  closest point to `0` on the line through `(1,2)` and `(0,1)`;
* for both polygons, consecutive vertices form a `ℤ`-basis of `ℤ²` (the `2 × 2` determinant of
  each pair of consecutive vertices is `1`), as the smooth Fano condition requires.

The edges are listed explicitly, not derived from the convex hulls, and the condition that the
origin lies in the interior is not stated. Not stated here: the actual question about `SL(n, ℤ)`
images of arbitrary smooth Fano polytopes.
-/

namespace OMA.S_mo_216280

/-- The squared Euclidean norm on `ℝ²`. -/
def normSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- The perpendicular foot from `0` to the line `AB` lies in the segment `[A, B]`. -/
def FootIn (A B : ℝ × ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, normSq (A + t • (B - A)) ≤ normSq (A + s • (B - A))

/-- The example of the question. -/
theorem main :
    (FootIn (1, 0) (0, 1) ∧ FootIn (0, 1) (-1, -1) ∧ FootIn (-1, -1) (1, 0)) ∧
    ¬ FootIn (1, 2) (0, 1) ∧
    ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![-1, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1) ∧
    ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![0, 1; -1, -3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![-1, -3; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1) := by
  sorry

end OMA.S_mo_216280
