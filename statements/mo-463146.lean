import Mathlib

open scoped NNReal
open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_463146

noncomputable def phi (x : ℝ) : ℝ := (2/5) * x

noncomputable def exponent (v x y : ℝ) : ℝ :=
  -(x^2/10) - (y-phi x)^2/(2*v)

noncomputable def density (v : ℝ≥0) (x y : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi*5))⁻¹ * (Real.sqrt (2*Real.pi*v))⁻¹) *
    Real.exp (exponent v x y)

noncomputable def drift (a b x y : ℝ) : ℝ := a*x-b*y

noncomputable def conditionalDrift (v : ℝ≥0) (a b x : ℝ) : ℝ :=
  ∫ y, drift a b x y ∂gaussianReal (phi x) v

/-- The stationary forward equation for dX=(Y-X)dt+√6 dW, dY=(aX-bY)dt. -/
def stationaryDensity (v : ℝ≥0) (a b : ℝ) : Prop :=
  ∀ x y, -(deriv (fun z ↦ (y-z)*density v z y) x) +
    3*deriv (fun z ↦ deriv (fun s ↦ density v s y) z) x -
    deriv (fun z ↦ drift a b x z*density v x z) y = 0

noncomputable def proposed (x : ℝ) : ℝ :=
  (phi x-x)*deriv phi x + 3*deriv (deriv phi) x

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (dX dW R : ℝ → E) (σ C : ℝ), 0 < σ → 0 ≤ C →
      (∀ h ∈ Set.Ioo (0:ℝ) 1, dX h = σ • dW h + R h ∧
        ‖dW h‖ = Real.sqrt h ∧ ‖R h‖ ≤ C*h) →
      ∀ K : ℝ, ∃ h ∈ Set.Ioo (0:ℝ) 1, K < ‖dX h‖/h) ∧
    (∀ (p m v f : ℝ → ℝ) (θ D : ℝ), Differentiable ℝ p → Differentiable ℝ m →
      (∀ x, θ*p x*(m x-x) = D*deriv p x) →
      (∀ x, p x*f x = deriv (fun u ↦ θ*p u*(v u+m u*(m u-u)) -
        D*deriv (fun s ↦ p s*m s) u) x) →
      ∀ x, p x*f x = deriv (fun u ↦ θ*p u*v u-D*p u*deriv m u) x) ∧
    stationaryDensity (1/5) 1 2 ∧ stationaryDensity (12/35) (4/7) 1 ∧
    (∀ v : ℝ≥0, v ≠ 0 → ∀ x,
      (∀ y, density v x y = gaussianPDFReal 0 5 x * gaussianPDFReal (phi x) v y) ∧
      (∫ y, density v x y) = gaussianPDFReal 0 5 x ∧
      (∫ y, y ∂gaussianReal (phi x) v) = phi x) ∧
    (∀ x, conditionalDrift (1/5) 1 2 x = x/5 ∧
      conditionalDrift (12/35) (4/7) 1 x = 6*x/35 ∧ proposed x = -6*x/25) := by
  sorry

end OMA.S_mo_463146

