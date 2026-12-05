import Mathlib

/-! # Normal cone inside normal cone
https://mathoverflow.net/questions/146074

We test the asserted isomorphism on the regular embedding of the origin in the
complex affine plane, with intermediate divisor the cusp `y²=x³`. We use the
affine hypersurface presentations: the normal cone of a principal divisor
is the divisor times a line, so its equation in coordinates `x,t,y` is still
`cusp x y`. At the origin the tangent cone of a hypersurface has equation the
lowest homogeneous part of its equation, i.e. the trailing coefficient after
scaling the coordinates by an indeterminate. The tangent cone of the ambient
plane at its origin is the plane itself.
-/
namespace OMA.S_mo_146074
open Polynomial
noncomputable section
abbrev Plane := Polynomial (Polynomial ℂ)
abbrev Space := Polynomial Plane
instance : CommRing Space := Polynomial.commRing

def x : Space := C (C (X : Polynomial ℂ))
def y : Space := X

def cusp {A : Type*} [CommRing A] (u v : A) := v^2 - u^3

/-- Scaling the coordinates of the ambient three-space. -/
def scaled : Polynomial Space := cusp (C x * X) (C y * X)

abbrev iteratedCone := Space ⧸ Ideal.span {scaled.trailingCoeff}

theorem main : Nonempty (Plane ≃+* iteratedCone) := by sorry
end
end OMA.S_mo_146074
