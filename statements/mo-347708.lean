import Mathlib
/-! # Noether intersection multiplicity for complete intersections
https://mathoverflow.net/questions/347708

On the first surface C (the coordinate plane), the equations of the second
surface restrict to x²,y². The first three clauses express regularity of
this sequence in C[x][y]: cancellation by x², cancellation by y² modulo
(x²), and properness of the joint ideal. The x-chart is (t,tb,tc,td);
ordinary complex closure suffices to witness membership in strict transforms.
-/
namespace OMA.S_mo_347708
abbrev Pt := ℂ × ℂ × ℂ × ℂ
def graph (f g : ℂ → ℂ → ℂ) : Set Pt :=
  {p | p.2.2.1 = f p.1 p.2.1 ∧ p.2.2.2 = g p.1 p.2.1}
def chart (p : Pt) : Pt := (p.1,p.1*p.2.1,p.1*p.2.2.1,p.1*p.2.2.2)
def strictChart (V : Set Pt) : Set Pt := closure {p | p.1 ≠ 0 ∧ chart p ∈ V}
abbrev A := Polynomial (Polynomial ℂ)
noncomputable def x : A := Polynomial.C Polynomial.X
noncomputable def y : A := Polynomial.X
theorem main :
  let C := graph (fun _ _ => 0) (fun _ _ => 0)
  let D := graph (fun u _ => u^2) (fun _ v => v^2)
  (∀ f : A, x^2 * f = 0 → f = 0) ∧
  (∀ f : A, x^2 ∣ y^2 * f → x^2 ∣ f) ∧
  (∀ f g : A, x^2 * f + y^2 * g ≠ 1) ∧
  C ∩ D = {(0,0,0,0)} ∧ ∀ b : ℂ, (0,b,0,0) ∈ strictChart C ∩ strictChart D := by sorry
end OMA.S_mo_347708
