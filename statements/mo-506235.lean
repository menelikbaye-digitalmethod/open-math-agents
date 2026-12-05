import Mathlib

/-! # Is the resolution of Kato's exotic nilpotent cone symplectic?
https://mathoverflow.net/questions/506235

In type C₁ the exotic resolution consists of pairs (line L in ℂ², vector v ∈ L):
the positive weight space is the standard highest weight line. Its two flag charts
write v=t(1,z) or v=s(w,1), so (w,s)=(1/z,zt). A holomorphic symplectic
form is specified by nowhere vanishing holomorphic coefficients of dz∧dt and
dw∧ds (closedness is automatic in complex dimension two). The overlap Jacobian
has determinant -1/z.
-/
namespace OMA.S_mo_506235

theorem main : ∃ f g : ℂ × ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ p, f p ≠ 0) ∧ (∀ p, g p ≠ 0) ∧
    ∀ z t : ℂ, z ≠ 0 → f (z,t) = -z⁻¹ * g (z⁻¹,z*t) := by sorry

end OMA.S_mo_506235
