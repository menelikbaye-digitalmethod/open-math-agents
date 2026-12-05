import Mathlib
/-! # A question about a paper of Bismut and Lebeau
Source: https://mathoverflow.net/questions/296971
We test the asserted identity on the closed unit circle in the Euclidean plane.
The angle is arclength, `normal` is the outward unit normal, and `tangent` is
its unit tangent. The tubular exponential is `tube`. The volume density is
the absolute determinant of its two partial derivatives (both reference
volume densities are one). In this one-dimensional example A(e)e is the
ordinary derivative of the unit tangent: its tangential component is zero.
Thus the proposed vector identity implies precisely `main`, its pairing
with the outward normal, for every angle.
-/
namespace OMA.S_mo_296971
noncomputable def normal (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)
noncomputable def tangent (t : ℝ) : ℝ × ℝ := (-Real.sin t, Real.cos t)
noncomputable def tube (t z : ℝ) : ℝ × ℝ := ((1+z)*Real.cos t, (1+z)*Real.sin t)
def det (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1
def dot (u v : ℝ × ℝ) : ℝ := u.1*v.1+u.2*v.2
noncomputable def density (t z : ℝ) : ℝ := |det (deriv (fun s => tube s z) t) (deriv (tube t) z)|
theorem main : ∀ t : ℝ, deriv (density t) 0 = -2 * dot (deriv tangent t) (normal t) := by sorry
end OMA.S_mo_296971
