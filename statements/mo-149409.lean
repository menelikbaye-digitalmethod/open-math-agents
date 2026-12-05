import Mathlib

/-! # Deformation of a family of curves in a surface
https://mathoverflow.net/questions/149409

A simultaneous counterexample over the complex affine line. Coordinates are homogeneous
`(x,y,w,z)`; X is the plane z=0. The fibers are the reduced lines x=t*y, z=0,
and C is the reduced line y=z=0. We use their affine cones. On the chart w=1 of X
the tangent directions at their common point are (t,1) and (1,0).
Nonempty Zariski opens in the affine parameter line are precisely the cofinite sets.
-/
namespace OMA.S_mo_149409
abbrev V := Fin 4 → ℂ
def line (t : ℂ) : Set V := {p | p 3 = 0 ∧ p 0 = t * p 1}
def fixedLine : Set V := {p | p 3 = 0 ∧ p 1 = 0}
def lin (l : V) (p : V) := l 0*p 0 + l 1*p 1 + l 2*p 2 + l 3*p 3
abbrev Q := Fin 10 → ℂ
def quad (q : Q) (p : V) := q 0*p 0^2 + q 1*p 0*p 1 + q 2*p 1^2 + q 3*p 0*p 2 + q 4*p 1*p 2 + q 5*p 2^2 + p 3*(q 6*p 0 + q 7*p 1 + q 8*p 2 + q 9*p 3)
/-- Projective Jacobian criterion (Euler's identity makes a critical point a zero). -/
def smoothQ (q : Q) := ∀ x y w z : ℂ,
  2*q 0*x + q 1*y + q 3*w + q 6*z = 0 →
  q 1*x + 2*q 2*y + q 4*w + q 7*z = 0 →
  q 3*x + q 4*y + 2*q 5*w + q 8*z = 0 →
  q 6*x + q 7*y + q 8*w + 2*q 9*z = 0 → x=0 ∧ y=0 ∧ w=0 ∧ z=0

theorem main :
  (∀ t : ℂ, (∀ p ∈ line t, p 3 = 0) ∧
    (![0,0,1,0] : V) ∈ line t ∩ fixedLine ∧ (t * (0:ℂ) - 1*1 ≠ 0) ∧
    ∃ q : Q, smoothQ q ∧ ∀ p ∈ line t ∪ fixedLine, quad q p = 0) ∧
  (∀ U : Set ℂ, Uᶜ.Finite →
    (∀ l : V, (∀ t ∈ U, ∀ p ∈ line t, lin l p = 0) → l 0=0 ∧ l 1=0 ∧ l 2=0) ∧
    ¬ ∃ q : Q, smoothQ q ∧ ∀ t ∈ U, ∀ p ∈ line t ∪ fixedLine, quad q p = 0) := by sorry
end OMA.S_mo_149409
