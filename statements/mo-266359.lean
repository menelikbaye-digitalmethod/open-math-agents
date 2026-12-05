import Mathlib
/-!
# Resolving complete intersections of quadrics with singularities
https://mathoverflow.net/questions/266359

Counterexample to the suggested reduced-center procedure. Homogeneous coordinates are x,y,z,w. The two quadrics cut out a curve (the union of the two plane conics z=±y, x²=yw), hence a complete intersection in P³. We use nonzero representatives and row dependence of the homogeneous Jacobian. At its unique singular point w=1, the x-chart blow-down is (x,u,v) ↦ (x,xu,xv). The proper transform is the closure away from x=0; the computed union of two complex lines is also its Zariski closure. The resulting chart is a graph over the plane curve v²=x², whose gradient vanishes at the origin. Since the reduced singular locus is a point, there is no other nonempty reduced stratum to use.
-/
namespace OMA.S_mo_266359
abbrev P := ℂ × ℂ × ℂ
def X (x y z w : ℂ) := y*w=x^2 ∧ z^2=y^2
def dependent (x y z w : ℂ) := ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a*(-2*x)=0 ∧ a*w+b*(-2*y)=0 ∧ b*(2*z)=0 ∧ a*y=0
def offExceptional : Set P := {p | p.1 ≠ 0 ∧ X p.1 (p.1*p.2.1) (p.1*p.2.2) 1}
def F (x v : ℂ) := v^2-x^2

theorem main :
 (∀ x y z w, X x y z w ↔ y*w=x^2 ∧ (z=y ∨ z= -y)) ∧
 (∀ x y z w, X x y z w → (x≠0 ∨ y≠0 ∨ z≠0 ∨ w≠0) → (dependent x y z w ↔ x=0 ∧ y=0 ∧ z=0 ∧ w≠0)) ∧
 closure offExceptional = {p : P | p.2.1=p.1 ∧ F p.1 p.2.2=0} ∧
 F 0 0=0 ∧ deriv (fun x => F x 0) 0=0 ∧ deriv (F 0) 0=0 := by sorry
end OMA.S_mo_266359
