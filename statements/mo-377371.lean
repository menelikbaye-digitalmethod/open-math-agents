import Mathlib
/-! # Vectors in complex three-space in Möbius geometry
https://mathoverflow.net/questions/377371

Identify a vector with a holomorphic infinitesimal motion on the sphere: in the affine coordinate its velocity is quadratic (in the reciprocal chart it is `-w² F(1/w)`). The velocity transforms by the derivative of the Möbius map. -/
namespace OMA.S_mo_377371
open Complex
abbrev V := ℂ × ℂ × ℂ
def vel (v : V) (t : ℂ) : ℂ := (I*v.2.1+v.2.2)*t^2-2*v.1*t+(I*v.2.1-v.2.2)
noncomputable def act (p q r s : ℂ) (v : V) : V :=
 let x := v.1; let y := v.2.1; let z := v.2.2; let d := p*s-q*r
 (((p*s+q*r)*x+(I*p*r+I*q*s)*y+(-p*r+q*s)*z)/d,
 ((-I*p*q-I*r*s)*x+((p^2+q^2+r^2+s^2)/2)*y+(I*(p^2-q^2+r^2-s^2)/2)*z)/d,
 ((-p*q+r*s)*x+(I*(-p^2-q^2+r^2+s^2)/2)*y+(p^2-q^2-r^2+s^2)/2*z)/d)
theorem main : (∀ a b c : ℂ, ∃! v : V, ∀ t, vel v t = a*t^2+b*t+c) ∧
 (∀ p q r s : ℂ, p*s-q*r ≠ 0 → ∀ v : V, ∀ t : ℂ, r*t+s ≠ 0 →
 vel (act p q r s v) ((p*t+q)/(r*t+s)) = (p*s-q*r)/(r*t+s)^2 * vel v t) := by sorry
end OMA.S_mo_377371
