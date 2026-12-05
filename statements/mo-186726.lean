import Mathlib
/-! # Projective tangent cones, ordinary singularities and blow-ups
https://mathoverflow.net/questions/186726

Coordinate counterexample family: quadrics in P⁴ given by a homogeneous ternary
quadratic form in the first three coordinates. The last two coordinates span the
vertex line. In either affine chart along the line the point tangent equation
is the same form in four direction variables (the fourth runs along the line).
The three blow-up charts substitute the radial variable times (1,u,v),
(u,1,v), (u,v,1); removing the radial square gives the indicated chart form.
-/
namespace OMA.S_mo_186726
abbrev V := Fin 3 → ℂ
abbrev Q := Fin 6 → ℂ
def form (q : Q) (x : V) := q 0*x 0^2 + q 1*x 1^2 + q 2*x 2^2 + q 3*x 0*x 1 + q 4*x 0*x 2 + q 5*x 1*x 2
def grad (q : Q) (x : V) : V := ![2*q 0*x 0+q 3*x 1+q 4*x 2, 2*q 1*x 1+q 3*x 0+q 5*x 2, 2*q 2*x 2+q 4*x 0+q 5*x 1]
def vertexLine (q : Q) := ∀ x : V, grad q x = 0 ↔ x = 0
/-- Jacobian test on the projectivized point tangent cone in P³. -/
def tangentSmooth (q : Q) := ∀ (x : V) (t : ℂ), (x ≠ 0 ∨ t ≠ 0) → form q x = 0 → grad q x ≠ 0
/-- In chart i the strict transform has equation form q x = 0 with x i = 1.
Its differential has no radial or line component, so smoothness and independence
from the exceptional differential dr are exactly the following chart test. -/
def resolvedTransverse (q : Q) := ∀ (i : Fin 3) (x : V), x i = 1 → form q x = 0 → ∃ j, j ≠ i ∧ grad q x j ≠ 0

theorem main : ∀ q : Q, vertexLine q → (tangentSmooth q ↔ resolvedTransverse q) := by sorry
end OMA.S_mo_186726
