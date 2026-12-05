import Mathlib

/-!
Source: https://mathoverflow.net/questions/441448

`X` and `Y` are real random variables on a probability space `(Ω, P)` and `C` is a Borel set.
`B_ε(x)` is the open interval `(x - ε, x + ε)`, i.e. `Metric.ball x ε`, and the limit is taken as
`ε → 0⁺`, the ratio being computed in `ℝ`. The conditional probability `P(Y ∈ C | X = x)` is only
defined up to a null set for the law of `X`; we take Mathlib's regular conditional distribution
`condDistrib Y X P` as the version (any two versions agree almost everywhere for the law of `X`),
and the claim is that the limit holds for almost every `x` with respect to the law of `X`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_441448

universe u

theorem main :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
      Measurable X → Measurable Y → ∀ C : Set ℝ, MeasurableSet C →
        ∀ᵐ x ∂(P.map X),
          Tendsto
            (fun ε : ℝ => P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ Metric.ball x ε}) /
              P.real {ω | X ω ∈ Metric.ball x ε})
            (𝓝[>] 0) (𝓝 (condDistrib Y X P x C).toReal) := by sorry

end OMA.S_mo_441448
