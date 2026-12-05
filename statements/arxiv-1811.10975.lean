import Mathlib

/-! Surrogate Accelerated Bayesian Inversion for the Determination of the Thermal Diffusivity of a Material
https://arxiv.org/abs/1811.10975 -/
namespace OMA.S_arxiv_1811_10975
open MeasureTheory Polynomial

/-- Explicit time steps for the spatially discretized transient heat equation,
written for the temperature rise above ambient. `D` is the mass-inverted
conduction operator, `H` the surface heat loss operator, and `b` the pulse
load per unit intensity (including its spatial profile and on/off history).
The two parameters are conductivity and pulse intensity, respectively. -/
noncomputable def temp {d : ℕ} (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (p : ℝ × ℝ) : ℕ → Fin d → ℝ
  | 0, _ => 0
  | t+1, i => temp dt D H b p t i + dt * (p.2 * b t i -
      ∑ j, (p.1 * D i j + H i j) * temp dt D H b p t j)

/-- The rear-face temperature record can be represented by precomputed univariate
polynomials, scaled by the unknown intensity. Evaluating this surrogate in the
Gaussian observation model gives a normalized joint posterior whose conductivity
marginal is exactly the one obtained from time stepping. -/
theorem main : ∀ (d n : ℕ) (dt : ℝ) (D H : Fin d → Fin d → ℝ) (b : ℕ → Fin d → ℝ)
    (w : Fin d → ℝ) (times : Fin n → ℕ),
    ∃ P : Fin n → Polynomial ℝ,
    (∀ (p : ℝ × ℝ) k, p.2 * (P k).eval p.1 = ∑ i, w i * temp dt D H b p (times k) i) ∧
    ∀ (prior : Measure (ℝ × ℝ)) [IsProbabilityMeasure prior] (y : Fin n → ℝ) (σ : ℝ) (_ : 0 < σ),
    let L := fun p : ℝ × ℝ => Real.exp (-(∑ k, (y k - p.2 * (P k).eval p.1)^2) / (2 * σ^2))
    let Z := ∫ p, L p ∂prior
    0 < Z ∧ Z ≤ 1 ∧ ∃ post : Measure (ℝ × ℝ), IsProbabilityMeasure post ∧
      (∀ s, MeasurableSet s → post.real s = (∫ p in s, L p ∂prior) / Z) ∧
      (∀ A, MeasurableSet A → (Measure.map Prod.fst post).real A =
        (∫ p in Prod.fst ⁻¹' A, Real.exp (-(∑ k, (y k - ∑ i, w i * temp dt D H b p (times k) i)^2) / (2 * σ^2)) ∂prior) / Z) := by sorry
end OMA.S_arxiv_1811_10975
