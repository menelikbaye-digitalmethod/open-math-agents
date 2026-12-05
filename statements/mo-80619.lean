import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Some weird relations among beta random variables

Source: https://mathoverflow.net/questions/80619 (John Jiang, 10 November 2011).

Let `X_i, Y_i, Z_i` be three iid families of standard normal random variables. The question
states that the random variable
`X₁/√(X₁²+X₂²) · Y₁/√(Y₁²+Y₂²) + X₂/√(X₁²+X₂²) · Y₂/√(Y₁²+Y₂²) · Z₁/√(Z₁²+Z₂²+Z₃²)`
has the same distribution as the first coordinate of a uniform random point of the
`2`-sphere, and asks for a probabilistic proof (the poster knew a proof through a product of
three plane rotations of `ℝ³`).

We state the distributional identity. The seven random variables
`X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃` are independent standard normal. The first coordinate of a uniform
random point of the `2`-sphere is realized as `Z₁/√(Z₁²+Z₂²+Z₃²)`, since `Z/‖Z‖` is uniform on
the sphere for a standard Gaussian vector `Z` of `ℝ³`. The conclusion is the equality of the two
laws (pushforward measures). Division by zero (an event of probability zero) follows the Lean
convention `x / 0 = 0`.
-/

namespace OMA.S_mo_80619

open MeasureTheory ProbabilityTheory

/-- The random variable of the question has the law of the first coordinate `Z₁/‖Z‖` of a
uniform random point of the `2`-sphere. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ Y₁ Y₂ Z₁ Z₂ Z₃ : Ω → ℝ),
      iIndepFun ![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] P →
      (∀ i, P.map (![X₁, X₂, Y₁, Y₂, Z₁, Z₂, Z₃] i) = gaussianReal 0 1) →
      P.map (fun ω => X₁ ω / √(X₁ ω ^ 2 + X₂ ω ^ 2) * (Y₁ ω / √(Y₁ ω ^ 2 + Y₂ ω ^ 2)) +
          X₂ ω / √(X₁ ω ^ 2 + X₂ ω ^ 2) * (Y₂ ω / √(Y₁ ω ^ 2 + Y₂ ω ^ 2)) *
            (Z₁ ω / √(Z₁ ω ^ 2 + Z₂ ω ^ 2 + Z₃ ω ^ 2))) =
        P.map (fun ω => Z₁ ω / √(Z₁ ω ^ 2 + Z₂ ω ^ 2 + Z₃ ω ^ 2)) := by
  sorry

end OMA.S_mo_80619
