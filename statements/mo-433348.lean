import Mathlib

open MeasureTheory Filter Topology Complex
open scoped NNReal

namespace OMA.S_mo_433348

/-- A Borel law `μ` on `ℝ` is compound Poisson, `CP(λ, η)`, if there are a rate `λ ≥ 0` and a
probability measure `η` on `ℝ` with characteristic function
`φ_μ(z) = exp (λ ∫ (e^{izx} - 1) dη(x))` (Sato, Lévy processes and infinitely divisible
distributions, Eq. (4.1); equivalently `μ` is the law of a Poisson(`λ`) random sum of i.i.d.
`η`-distributed variables, and this is Eq. (I) of the question with finite
`ν = λ η`). -/
def IsCompoundPoisson (μ : Measure ℝ) : Prop :=
  ∃ (lam : ℝ≥0) (η : Measure ℝ), IsProbabilityMeasure η ∧
    ∀ z : ℝ, charFun μ z = cexp (lam * ∫ x, (cexp (z * x * I) - 1) ∂η)

/-- Question (pre-screened claim): the weak limit of compound Poisson laws need not be compound
Poisson. There is a sequence of compound Poisson probability laws converging weakly to a
probability law that is not compound Poisson. -/
theorem main :
    ∃ (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ n, IsCompoundPoisson (μ n : Measure ℝ)) ∧
      Tendsto μ atTop (𝓝 ν) ∧
      ¬ IsCompoundPoisson (ν : Measure ℝ) := by
  sorry

end OMA.S_mo_433348
