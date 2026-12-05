import Mathlib

/-!
# Finiteness of the unit sublevel volume of a homogeneous form

Source: https://mathoverflow.net/questions/254059
Credit: @hbghlyj

This states the sphere-integrability criterion obtained from the polar-coordinate
identity in the answer. The criterion uses the surface measure induced by
Lebesgue measure and assigns infinite integrand at zeros of the form.
-/

open MeasureTheory

namespace OMA.S_mo_254059

theorem main :
    ∀ (n d : ℕ) (F : MvPolynomial (Fin n) ℝ),
      0 < n → 2 ≤ d → F.IsHomogeneous d →
      let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
      μ {x | |MvPolynomial.eval (fun i => x i) F| ≤ 1} < ⊤ ↔
        (∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ENNReal.rpow (ENNReal.ofReal |MvPolynomial.eval (fun i => θ.val i) F|)
              (-(n : ℝ) / (d : ℝ)) ∂μ.toSphere) < ⊤ := by
  sorry

end OMA.S_mo_254059
