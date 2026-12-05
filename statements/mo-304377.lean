import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# MathOverflow 304377: Pascal's theorem for a spherical hexagon

Source: https://mathoverflow.net/questions/304377

A cyclic spherical hexagon is a hexagon whose six vertices `v 0, ..., v 5` lie on the unit
sphere of `ℝ³` and on a common circle of that sphere, i.e. on a common plane `u ⬝ᵥ x = c`
(with `u ≠ 0`); its sides are arcs of great circles.  The great circle through `v i` and
`v j` is cut out by the plane through the origin with normal `v i ⨯₃ v j`, so two great
circles with normals `n` and `n'` meet in the antipodal pair `± (n ⨯₃ n') / ‖n ⨯₃ n'‖`.

Pascal's theorem for the spherical hexagon asserts that the three intersection points of the
pairs of opposite sides `(v0 v1, v3 v4)`, `(v1 v2, v4 v5)`, `(v2 v3, v5 v0)` lie on one great
circle, i.e. the three direction vectors `(v 0 ⨯₃ v 1) ⨯₃ (v 3 ⨯₃ v 4)`, etc., lie in a common
plane through the origin: their determinant vanishes.  (The question asks for a proof of
this fact, which the asker observed experimentally.)
-/

namespace OMA.S_mo_304377

open Matrix

theorem main : ∀ (v : Fin 6 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (c : ℝ),
    (∀ i, v i ⬝ᵥ v i = 1) → u ≠ 0 → (∀ i, u ⬝ᵥ v i = c) →
    Matrix.det (Matrix.of ![(v 0 ⨯₃ v 1) ⨯₃ (v 3 ⨯₃ v 4), (v 1 ⨯₃ v 2) ⨯₃ (v 4 ⨯₃ v 5),
      (v 2 ⨯₃ v 3) ⨯₃ (v 5 ⨯₃ v 0)]) = 0 := by
  sorry

end OMA.S_mo_304377
