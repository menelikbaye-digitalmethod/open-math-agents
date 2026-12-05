import Mathlib

/-!
# Concentration of the quotient of random variables
Source: https://mathoverflow.net/questions/232525

Let `X_1, ..., X_n` be i.i.d. standard Gaussian random variables (`gaussianReal 0 1`)
and let `α_1, ..., α_n > 0` be positive real weights (`n ≥ 1`). For any `t > 0`,
we establish the sub-Gaussian/sub-exponential two-sided concentration inequality
for the weighted quotient `(∑ i, α i * X i) / (∑ i, α i * (X i)^2)` by
rearranging the event into a linear combination of independent terms
`X i + t * (1 - (X i)^2)` and optimizing the Chernoff bound.
-/

namespace OMA.S_mo_232525

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure P]
      {n : ℕ} (_ : 1 ≤ n) (X : Fin n → Ω → ℝ)
      (_ : ProbabilityTheory.iIndepFun X P)
      (_ : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal 0 1) P)
      (α : Fin n → ℝ) (_ : ∀ i, 0 < α i)
      {t : ℝ} (_ : 0 < t),
      (P {ω | t ≤ |(∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)|}).toReal ≤
        2 * Real.exp (-(t ^ 2 / (2 * (1 + 2 * t ^ 2))) *
          (∑ i, α i) ^ 2 / (∑ i, α i ^ 2)) := by
  sorry

end OMA.S_mo_232525
