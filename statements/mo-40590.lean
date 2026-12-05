import Mathlib

/-!
# Quantitative Fredholm theory: norm of (I+K)^{-1} via the spectrum of K

Source: https://mathoverflow.net/questions/40590
-- Credit: @max-otc

Claim (Florian's answer, refuted in the comments by Jeff Schenker): for a Banach space `X`
and a compact operator `K : X → X` such that `I + K` is injective, the operator `I + K` is
invertible and `‖(I+K)^{-1}‖ = d(S, -1)^{-1}`, where `S` is the spectrum of `K`.
The identity is true for normal operators on a Hilbert space but not in general
(e.g. Jordan blocks).

Conventions: `X` is a complex Banach space (so that the spectrum is the usual one),
`K` is a bounded linear operator with `IsCompactOperator K`, `d(S, -1)` is
`Metric.infDist (-1) (spectrum ℂ K)`, and the inverse is a bounded two-sided inverse `L`
of `I + K`.
-/

namespace OMA.S_mo_40590

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (K : X →L[ℂ] X),
      IsCompactOperator K →
      Function.Injective (ContinuousLinearMap.id ℂ X + K) →
      ∃ L : X →L[ℂ] X,
        L.comp (ContinuousLinearMap.id ℂ X + K) = ContinuousLinearMap.id ℂ X ∧
        (ContinuousLinearMap.id ℂ X + K).comp L = ContinuousLinearMap.id ℂ X ∧
        ‖L‖ = (Metric.infDist (-1 : ℂ) (spectrum ℂ K))⁻¹ := by
  sorry

end OMA.S_mo_40590
