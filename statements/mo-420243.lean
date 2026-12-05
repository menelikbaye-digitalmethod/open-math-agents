import Mathlib
/-! # Birationally equivalent elliptic curves and singularities
Source: https://mathoverflow.net/questions/420243
The rational maps identify the indicated open sets. The differential has a
minus sign: dz/w = -dx/y wherever the quotients make sense. At z=a one can
cancel on the w=b sheet, or use the chart u=1/x, v=y/x² at a pole. In that
chart dx/y=-du/v is regular at u=0 since v=±1. In contrast the ordinary
plane projective quartic has a singular point [0:1:0].
-/
namespace OMA.S_mo_420243
noncomputable def cubic (a b c z w : ℂ) : Prop :=
  w^2 = 4*z^3-z*(3*a^2+c)-(a^3-a*c-b^2)
noncomputable def quartic (a b c x y : ℂ) : Prop :=
  y^2 = x^4-6*a*x^2+4*b*x+c
noncomputable def X (a b z w : ℂ) := (w-b)/(2*(z-a))
noncomputable def Y (a b z w : ℂ) := (w-b)^2/(4*(z-a)^2)-2*z-a
noncomputable def Z (a x y : ℂ) := (x^2-y-a)/2
noncomputable def W (a b x y : ℂ) := x^3-x*y-3*x*a+b
noncomputable def H (a b c u v t : ℂ) :=
  v^2*t^2-u^4+6*a*u^2*t^2-4*b*u*t^3-c*t^4

theorem main :
  (∀ a b c z w : ℂ, cubic a b c z w → z ≠ a →
    quartic a b c (X a b z w) (Y a b z w) ∧
    Z a (X a b z w) (Y a b z w) = z ∧
    W a b (X a b z w) (Y a b z w) = w) ∧
  (∀ a b c x y : ℂ, quartic a b c x y → x^2-y-3*a ≠ 0 →
    cubic a b c (Z a x y) (W a b x y) ∧ Z a x y ≠ a ∧
    X a b (Z a x y) (W a b x y) = x ∧
    Y a b (Z a x y) (W a b x y) = y) ∧
  (∀ a b c z w dz dw : ℂ, cubic a b c z w → z ≠ a →
    2*w*dw = (12*z^2-(3*a^2+c))*dz →
    w*((dw*(z-a)-(w-b)*dz)/(2*(z-a)^2)) = -Y a b z w*dz) ∧
  (∀ a b c z w : ℂ, cubic a b c z w → z ≠ a → w+b ≠ 0 →
    X a b z w = (4*z^2+4*a*z+a^2-c)/(2*(w+b))) ∧
  (∀ a b c x y : ℂ, quartic a b c x y → x ≠ 0 →
    let u := 1/x; let v := y/x^2
    v^2 = 1-6*a*u^2+4*b*u^3+c*u^4 ∧
      ∀ dx : ℂ, dx/y = -((-dx/x^2)/v)) ∧
  (∀ a b c : ℂ, H a b c 0 1 0 = 0 ∧
    deriv (fun u => H a b c u 1 0) 0 = 0 ∧
    deriv (fun v => H a b c 0 v 0) 1 = 0 ∧
    deriv (fun t => H a b c 0 1 t) 0 = 0) := by sorry
end OMA.S_mo_420243
