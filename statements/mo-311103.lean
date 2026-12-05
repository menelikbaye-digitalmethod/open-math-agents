import Mathlib
/-! # Galois actions on cohomology rings of algebraic varieties
https://mathoverflow.net/questions/311103

Take Spec F₃[T]/(T²+1). Its geometric points are the roots below. As a finite étale scheme over an algebraic closure it is a disjoint union of points: its entire geometric étale cohomology with F₂ coefficients is the function ring in degree zero. The ring recovers the geometric Galois set via its primitive idempotents. -/
namespace OMA.S_mo_311103
abbrev K := AlgebraicClosure (ZMod 3)
abbrev X := {x : K // x^2 = -1}
abbrev H := X → ZMod 2
noncomputable def delta (x : X) : H := by classical exact fun y => if y = x then 1 else 0
def Primitive (e : H) := e * e = e ∧ e ≠ 0 ∧ ∀ f : H, f*f = f → f*e = f → f = 0 ∨ f = e
theorem main : ∃ ρ : Gal(K/ZMod 3) →* (H ≃+* H),
 (∀ g f (x : X), ρ g f ⟨g x.val, by rw [← map_pow, x.property]; simp⟩ = f x) ∧
 (∀ e : H, Primitive e ↔ ∃! x, delta x = e) ∧
 ∃ (g : Gal(K/ZMod 3)) (x y : X), x ≠ y ∧ (∀ z : X, z = x ∨ z = y) ∧ ρ g (delta x) = delta y := by sorry
end OMA.S_mo_311103
