import Mathlib
/-! # Parallel Transport and Geodesic Triangles on a Hadamard Manifold
https://mathoverflow.net/questions/485471

The proposed universal law restricted to vertical transport segments in the Poincaré upper half-plane. In the orthonormal frame (v∂u,v∂v), vertical parallel transport is the identity. The log components below are distance times the unit initial tangent of the boundary-orthogonal geodesic semicircle (or vertical line).
-/
namespace OMA.S_mo_485471
noncomputable def logVec (p q : UpperHalfPlane) : ℝ × ℝ :=
 let d := dist p q
 (d / Real.sinh d * ((q.re-p.re)/q.im), d / Real.sinh d * (((q.re-p.re)^2+q.im^2-p.im^2)/(2*p.im*q.im)))
theorem main : ∀ x y z : UpperHalfPlane, x.re = y.re → logVec y z + logVec x y = logVec x z := by sorry
end OMA.S_mo_485471
