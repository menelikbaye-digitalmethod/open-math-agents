import Mathlib

/-!
# Sufficient and necessary conditions for decomposing the sum of random variables

Source: https://mathoverflow.net/questions/377561
Credit: @harryxo

For given nonnegative weights summing to one and prescribed means in the open unit
interval, the question asks when a unit-interval random variable is a weighted sum
of unit-interval random variables with those means.

Formalization notes:
* All random variables are measurable functions on the same arbitrary probability
  space. They take values in the closed unit interval and no independence is imposed.
* The weighted-sum equality is almost sure. It can also be imposed pointwise by
  taking every summand equal to the given variable on the measurable null set of
  failure.
* The criterion consists of equality of total means and, for each subset of the
  indices, an upper bound on its weighted mean. Pointwise, the weighted sum for
  that subset is bounded by both the given random variable and the subset weight.
* Zero weights are permitted. Their prescribed means can be realized by constant
  random variables.
-/

namespace OMA.S_mo_377561

open MeasureTheory

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (h α : Fin n → ℝ) (S : Ω → ℝ),
    (∀ i, 0 ≤ h i) → (∑ i, h i = 1) →
    (∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) →
    Measurable S → (∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) →
    ((∃ X : Fin n → Ω → ℝ, (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂μ, ∑ i, h i * X i ω = S ω) ∧
      (∀ i, (∫ ω, X i ω ∂μ) = α i)) ↔
    (∫ ω, S ω ∂μ) = ∑ i, h i * α i ∧
      ∀ A : Finset (Fin n), ∑ i ∈ A, h i * α i ≤
        ∫ ω, min (S ω) (∑ i ∈ A, h i) ∂μ) := by
  sorry

end OMA.S_mo_377561
