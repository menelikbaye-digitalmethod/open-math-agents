import Mathlib

/-!
# Sub-Gaussian marginals and Lipschitz concentration

Source: https://mathoverflow.net/questions/220311 (gappy3000, CC BY-SA 4.0)

Lipschitz means Lipschitz for the Euclidean norm. The first conclusion treats
the displayed bound with prefactor one, even in dimension one. The second
allows any finite positive prefactor and asks for a dimension-independent rate.
-/

open MeasureTheory

namespace OMA.S_mo_220311

def Bound (n : ℕ) (A c : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      Measurable X →
      (∀ i (a : ℝ), Integrable (fun ω => Real.exp (a * X ω i)) μ ∧
        (∫ ω, Real.exp (a * X ω i) ∂μ) ≤ Real.exp (a ^ 2 / 2)) →
      LipschitzWith 1 f → Integrable (fun ω => f (X ω)) μ →
      ∀ ε : ℝ, 0 < ε →
      μ.real {ω | ε < |f (X ω) - (∫ ω', f (X ω') ∂μ)|} ≤ A * Real.exp (-c * ε ^ 2)

theorem main :
    (∀ c : ℝ, 0 < c → ¬ Bound 1 1 c) ∧
    (∀ A c : ℝ, 0 < A → 0 < c → ∃ n, ¬ Bound n A c) := by
  sorry

end OMA.S_mo_220311
