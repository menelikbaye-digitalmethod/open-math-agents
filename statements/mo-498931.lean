import Mathlib

namespace OMA.S_mo_498931

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- MathOverflow 498931 states three equivalent properties of conditional expectation.
We specify the joint law by the law β of Y and the conditional law K y of X given Y.
Then α = K ∘ₘ β is the law of X. Kernel integration defines the adjoint T, and its
integral pairing with every bounded test function characterizes Sg = E[g(Y) | X]. -/
theorem main :
    ∀ (β : Measure ℝ) [IsProbabilityMeasure β] (K : Kernel ℝ ℝ) [IsMarkovKernel K],
    let α := K ∘ₘ β
    ∀ (S : Lp ℝ 1 β →L[ℝ] Lp ℝ 1 α) (T : Lp ℝ ∞ α →L[ℝ] Lp ℝ ∞ β),
    (∀ f : Lp ℝ ∞ α, ⇑(T f) =ᵐ[β] fun y => ∫ x, f x ∂K y) →
    (∀ (f : Lp ℝ ∞ α) (g : Lp ℝ 1 β),
      (∫ x, f x * S g x ∂α) = ∫ y, T f y * g y ∂β) →
    let concentrates := ∀ A : Set ℝ, MeasurableSet A → 0 < α A →
      essSup (fun y => K y A) β = 1
    let isometric := ∀ f : Lp ℝ ∞ α, ‖T f‖ = ‖f‖
    let ontoBall := S '' Metric.ball 0 1 = Metric.ball 0 1
    (concentrates ↔ isometric) ∧ (isometric ↔ ontoBall) := by
  sorry

end OMA.S_mo_498931
