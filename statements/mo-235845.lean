import Mathlib

/-! Source: https://mathoverflow.net/questions/235845 -/

namespace OMA.S_mo_235845

open Polynomial

/-- Given an isolate for an algebraic number, draw a rational shift from any
chosen finite distribution. Horner evaluation of the input polynomial at
`X - C r` uses quadratic many rational coefficient operations. The selected
root and its isolating disk require only translation, with unchanged radius. -/
theorem main :
    ∀ (α center : ℂ) (radius : ℝ), IsIntegral ℚ α →
      dist α center < radius →
      (∀ z : ℂ, dist z center < radius →
        aeval z (minpoly ℚ α) = 0 → z = α) →
      ∀ r : ℚ,
        let q := (minpoly ℚ α).comp (X - C r)
        let β := α + (r : ℂ)
        let center' := center + (r : ℂ)
        β ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) ∧
        q = minpoly ℚ β ∧ q.natDegree = (minpoly ℚ α).natDegree ∧
        dist β center' < radius ∧
        ∀ z : ℂ, dist z center' < radius → aeval z q = 0 → z = β := by sorry

end OMA.S_mo_235845
