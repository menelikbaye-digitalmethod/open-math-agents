import Mathlib

/-!
Source: https://mathoverflow.net/questions/207649
Credit: @joaonevess

Question (quoted):
Consider three independent, normally distributed RVs:
$YA \sim N(a,\sigma ^{2}),$ $YB\sim N(b,\sigma ^{2})$ and
$YC\sim N(c,\sigma ^{2})$. What is the probability that $YA$ is the maximum?

The answer beginning Since gives the bivariate Gaussian tail
$L((b-a)/(\sqrt{2}\sigma),(c-a)/(\sqrt{2}\sigma),1/2)$.
The three coordinates are YA, YB and YC, in order, and m is their vector
of means. HasLaw uses variance as the second Gaussian parameter, with
positive standard deviation σ. The event is the two strict inequalities
in the question. correlatedTail is the answer's displayed integral L at
correlation 1/2, with its constants simplified. It uses the nonnegative
Lebesgue integral; including the endpoints of the tails is immaterial.
-/

namespace OMA.S_mo_207649

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def correlatedTail (h k : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi h, ∫⁻ y in Set.Ioi k,
    ENNReal.ofReal
      ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x^2 - x*y + y^2) / (3/2)))

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (m : Fin 3 → ℝ) (σ : ℝ) (_hσ : 0 < σ)
      (X : Fin 3 → Ω → ℝ),
    iIndepFun X P →
    (∀ i, HasLaw (X i) (gaussianReal (m i) (σ^2).toNNReal) P) →
    P {w | X 1 w < X 0 w ∧ X 2 w < X 0 w} =
      correlatedTail ((m 1 - m 0)/(Real.sqrt 2 * σ)) ((m 2 - m 0)/(Real.sqrt 2 * σ)) := by
  sorry

end OMA.S_mo_207649
