import Mathlib

/-!
# Probabilistic inequality for sum of squares of zero mean Gaussian random variables

Source: https://mathoverflow.net/questions/363972
Credit: @Andyi955

Let `X_1, ..., X_n` be i.i.d. standard normal random variables. MathOverflow #363972 asks
how to show that there exists a universal constant `c > 0` such that for every `n > 0`
and every `a_1, ..., a_n > 0`,
`P(∑_{k=1}^n a_k X_k^2 > ∑_{k=1}^n a_k + c * √(∑_{k=1}^n a_k^2)) > c`.

## Encoding

* We quantify over all positive integers `n : ℕ` (`0 < n`), all strictly positive weight
  vectors `a : Fin n → ℝ` (`∀ k, 0 < a k`), and all probability spaces `(Ω, P)` carrying
  `n` measurable independent random variables `X : Fin n → Ω → ℝ` each with standard
  normal law `ProbabilityTheory.gaussianReal 0 1`.
* `P.real` denotes the real-valued probability of an event (`MeasureTheory.Measure.real`).
* Quantifying over `Ω : Type` is without loss of generality because the event probability
  depends only on the joint law `(gaussianReal 0 1)^n` on `Fin n → ℝ : Type`.
-/

namespace OMA.S_mo_363972

open MeasureTheory ProbabilityTheory

/-- **MathOverflow #363972**: There exists a universal constant `c > 0` such that for every
`n > 0`, every `a_1, ..., a_n > 0`, and any `n` i.i.d. standard normal random variables
`X_1, ..., X_n`,
`P(∑ k, a k * (X k)^2 > ∑ k, a k + c * √(∑ k, (a k)^2)) > c`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ k, 0 < a k) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → ℝ),
        (∀ k, Measurable (X k)) →
        iIndepFun X P →
        (∀ k, P.map (X k) = gaussianReal 0 1) →
        P.real {ω | ∑ k, a k * (X k ω) ^ 2 >
          ∑ k, a k + c * Real.sqrt (∑ k, (a k) ^ 2)} > c := by
  sorry

end OMA.S_mo_363972
