import Mathlib

/-! # Rational solutions of x (y - z) y (z - x) z (x - y) = t²
Source: https://mathoverflow.net/questions/103413 -/
namespace OMA.S_mo_103413

def Solutions (x y z t : ℚ) : Prop := x * (y-z) * y * (z-x) * z * (x-y) = t^2

def B (a u : ℚ) : ℚ := 1+a-u^2*a/(a-1)
def Level (u x y z : ℚ) : Prop := (y-z)*(z-x)*(x-y) = u^2*x*y*z

structure Point where
  x : ℚ
  y : ℚ
  z : ℚ
  t : ℚ
  solution : Solutions x y z t
  nondegenerate : x*y*z*t ≠ 0

def Point.u (p : Point) : ℚ := p.t / (p.x*p.y*p.z)

/-- One fixed-u root exchange, with t recomputed using the same u. -/
def Step (p q : Point) : Prop :=
  p.u = q.u ∧
    ((q.x = p.y*p.z/p.x ∧ q.y = p.y ∧ q.z = p.z) ∨
     (q.x = p.x ∧ q.y = p.z*p.x/p.y ∧ q.z = p.z) ∨
     (q.x = p.x ∧ q.y = p.y ∧ q.z = p.x*p.y/p.z))

/-- The disjoint fixed-u lattices (connected components of the root exchanges). -/
def Lattices := Quot (Relation.EqvGen Step)

theorem main :
  (∀ x y z t : ℚ, Solutions x y z t ↔
    ((x*y*z*(y-z)*(z-x)*(x-y) = 0) ∧ t = 0) ∨
    (∃ s a u d : ℚ, s ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ u ≠ 0 ∧
      d^2 = B a u ^ 2 - 4*a ∧
      x = s*a ∧ y = s ∧ z = s*((B a u + d)/2) ∧ t = x*y*z*u)) ∧
  (∀ u x y z : ℚ, Level u x y z → x*y*z ≠ 0 →
    Level u (y*z/x) y z ∧ Level u x (z*x/y) z ∧ Level u x y (x*y/z)) ∧
  (∀ u : ℚ, u ≠ 0 → u ≠ 1 → u ≠ -1 → ∃ p : Point, p.u = u) ∧
  (Countable Lattices ∧ Infinite Lattices) ∧
  (∀ x y z t : ℚ, Solutions x y z t → t ≠ 0 →
    let v := t/(x*(y-z))
    let z' := -y*(z-x)/(y-z)
    let t' := x*(y-z')*v
    x*y*z'*t' ≠ 0 ∧ Solutions x y z' t' ∧
      t'/(x*y*z') = (t/(x*y*z)) * ((x-y)*z/((y-z)*(z-x)))) := by sorry

end OMA.S_mo_103413
