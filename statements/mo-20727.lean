import Mathlib

/-! # Generalizing the Wilson score confidence interval to other distributions
https://mathoverflow.net/questions/20727

A distribution-free alternative for ranking by a lower confidence limit for the mean:
for ratings on any bounded scale (continuous or discrete), subtract a Hoeffding
margin from the sample mean. The tuning parameter `t` gives error at most `exp (-t²)`.
-/
namespace OMA.S_mo_20727
open MeasureTheory ProbabilityTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 0 < n → (X : Fin n → Ω → ℝ) → (a b m t : ℝ) → a < b → 0 < t →
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) →
    (∀ i, ∫ ω, X i ω ∂P = m) →
    P.real {ω | m < (∑ i, X i ω) / n - (b-a)*t / Real.sqrt (2*n)} ≤ Real.exp (-(t^2)) := by sorry
end OMA.S_mo_20727
