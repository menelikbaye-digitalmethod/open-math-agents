import Mathlib

namespace OMA.S_mo_81250

/-- https://mathoverflow.net/questions/81250
For the finite-measure quadratic functional ∑ wᵢ(fᵢ−aᵢ)², with wᵢ≥0
and 0≤fᵢ≤1, the pointwise clipped value min(1,max(0,aᵢ)) is a global
minimizer. This rigorously illustrates coordinatewise minimization for
this particular functional, not for general coupled integral expressions. -/
theorem main : ∀ (n : ℕ) (a w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i),
    (∀ i, 0 ≤ min 1 (max 0 (a i)) ∧ min 1 (max 0 (a i)) ≤ 1) ∧
    (∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      (∑ i, w i * (min 1 (max 0 (a i)) - a i)^2) ≤
        ∑ i, w i * (f i - a i)^2) := by
  sorry

end OMA.S_mo_81250
