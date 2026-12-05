import Mathlib
/-! # Differential geometry of Limaçons
https://mathoverflow.net/questions/139913

Translate the directing circle's center to the origin; measure the angle from the positive vertical toward the positive horizontal. `F=0` is incidence. The ODE is written for a parametrized curve with velocity `(u,v)` (so vertical tangents are allowed). Its lifted version uses a unit normal `(i,j)` and the contact equation `i*u+j*v=0` on the space of contact elements. -/
namespace OMA.S_mo_139913
noncomputable section
open Real
def f (R a b t : ℝ) : ℝ × ℝ × ℝ := (R*sin t, R*cos t, sqrt ((R*sin t-a)^2+(R*cos t-b)^2))
def F (a b h k x y : ℝ) := (x-h)^2+(y-k)^2-((a-h)^2+(b-k)^2)
theorem main : ∀ R a b t x y u v : ℝ, 0 < R →
  let h := R*sin t; let k := R*cos t; let r := (f R a b t).2.2
  let s := 2*(R-a*sin t-b*cos t)
  (f R a b t = (h,k,r) ∧ 0 ≤ r ∧ (a-h)^2+(b-k)^2=r^2) ∧
  (HasDerivAt (fun z => F a b (R*sin z) (R*cos z) x y) (2*R*((y-b)*sin t-(x-a)*cos t)) t) ∧
  ((F a b h k x y = 0 ∧ 2*R*((y-b)*sin t-(x-a)*cos t)=0) ↔
    (x=a ∧ y=b) ∨ (x=a+s*sin t ∧ y=b+s*cos t)) ∧
  (a=0 → b=R → s=2*R*(1-cos t)) ∧
  (F a b h k x y = 0 → 0 < r →
   (((x-h)*u+(y-k)*v=0) ↔ ∃ i j : ℝ, i^2+j^2=1 ∧ x=h+r*i ∧ y=k+r*j ∧ i*u+j*v=0)) ∧
  (let D := (x-a)*v-(y-b)*u; let A := (x^2+y^2-a^2-b^2)/2; let B := x*u+y*v
   D ≠ 0 → ((∃ H K : ℝ, H^2+K^2=R^2 ∧ F a b H K x y=0 ∧ (x-H)*u+(y-K)*v=0) ↔
    (A*v-(y-b)*B)^2+((x-a)*B-A*u)^2=R^2*D^2)) := by sorry
end
end OMA.S_mo_139913
