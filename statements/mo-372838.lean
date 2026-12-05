import Mathlib

/-! Can one define a bounded noise process by conditioning standard Gaussian white noise on the assumption of boundedness?
Source: https://mathoverflow.net/questions/372838 -/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_372838

/-- We use the white-noise integrals on the disjoint unit intervals `(n,n+1]`:
these are independent standard normal variables. A bounded representative must recover
all of them by integration. Both boundedness events are null and the normalized
restriction to the bounded-representative event is the zero measure. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    iIndepFun X P → (∀ n, P.map (X n) = gaussianReal 0 1) →
    (∀ n, Measurable (X n)) →
    let B : Set Ω := {ω | ∃ f : ℝ → ℝ, Measurable f ∧
      (∃ C : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), |f t| ≤ C) ∧
      ∀ n : ℕ, X n ω = ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), f t}
    P {ω | ∃ K : ℕ, ∀ n, |X n ω| ≤ (K : ℝ)} = 0 ∧
    P B = 0 ∧ ProbabilityTheory.cond P B = 0 := by sorry

end OMA.S_mo_372838
