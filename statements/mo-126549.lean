import Mathlib

/-! # A probability problem
Source: https://mathoverflow.net/questions/126549

An interval-probability bound using only the density of the lower approximant.
The density hypotheses give the laws on all Borel sets. -/
namespace OMA.S_mo_126549
open MeasureTheory Set
open scoped ENNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (fX fY : ℝ → ℝ≥0∞), Measurable X → Measurable Y →
    Measurable fX → Measurable fY →
    (∀ S : Set ℝ, MeasurableSet S → P (X ⁻¹' S) = ∫⁻ t in S, fX t) →
    (∀ S : Set ℝ, MeasurableSet S → P (Y ⁻¹' S) = ∫⁻ t in S, fY t) →
    ∀ β a ε : ℝ, 1 < β → 0 < a → 0 < ε →
    (∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ Y ω ∧ Y ω ≤ β * X ω) →
    (∫⁻ t in Icc a (a * (1 + ε)), fY t) ≤ ∫⁻ t in Icc (a / β) (a * (1 + ε)), fX t := by sorry
end OMA.S_mo_126549
