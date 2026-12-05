import Mathlib

/-! Source: https://mathoverflow.net/questions/412115
The remainder integrands are as in equation (3.4) of arXiv:math/0509199.
-/

open MeasureTheory

namespace OMA.S_mo_412115

/-- Here (w) is the norm of the shifted position, (z) its first
coordinate, (p,q) are the first and second derivatives of the shift,
(D) is the first spatial derivative of (f), and (G) is the norm of
the spatial gradient. The support constraint is imposed wherever (f
e0). -/
theorem main : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    (R α A B : ℝ) (w z p q G : X → ℝ) (f D : X → ℂ),
    0 < R → 0 ≤ A → 0 ≤ B → max 1 (A ^ 2 + B) * R ^ 2 ≤ α →
    (∀ x, |z x| ≤ w x ∧ |p x| ≤ A ∧ |q x| ≤ B ∧ ‖D x‖ ≤ G x) →
    (∀ x, f x ≠ 0 → 1 ≤ w x) →
    Integrable (fun x => w x ^ 2 * ‖f x‖ ^ 2) μ →
    Integrable (fun x => G x ^ 2) μ →
    Integrable (fun x => (z x * q x + p x ^ 2) * ‖f x‖ ^ 2) μ →
    Integrable (fun x => (p x : ℂ) * star (f x) * D x) μ →
    |2 * α * (∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ)| +
      ‖(8 * α / R : ℝ) • (Complex.I * (∫ x, (p x : ℂ) * star (f x) * D x ∂μ))‖ ≤
    (16 * α ^ 3 / R ^ 4 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) +
      8 * α / R ^ 2 * (∫ x, G x ^ 2 ∂μ)) / 2 := by sorry

end OMA.S_mo_412115
