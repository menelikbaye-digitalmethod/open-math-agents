import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-!
# Normalized fragmentation moments are nonincreasing and convex

Mustapha Mokhtar-Kharroubi and Jacek Banasiak,
*On spectral gaps of growth-fragmentation semigroups in higher moment spaces*,
Proposition 4.
https://arxiv.org/abs/2201.04832

For a positive nondecreasing weight and a fixed positive parent size, the
normalized kernel moment is nonincreasing and convex in its exponent.
The normalization is placed inside the integral. Since the divisor is
positive and independent of the integration variable, the integrability
condition is equivalent to that in the proposition.
-/

namespace OMA.S_arxiv_2201_04832

open MeasureTheory Set

noncomputable def momentDensity (f b : ℝ → ℝ) (y α x : ℝ) : ℝ :=
  (f x / f y) ^ α * b x

noncomputable def normalizedMoment (f b : ℝ → ℝ) (y α : ℝ) : ℝ :=
  ∫ x in Ioo 0 y, momentDensity f b y α x

theorem main : ∀ (f b : ℝ → ℝ) (y α₀ : ℝ), 0 < y → 0 < α₀ →
    (∀ x ∈ Ioi (0 : ℝ), 0 < f x) → MonotoneOn f (Ioi 0) →
    (∀ x ∈ Ioo 0 y, 0 ≤ b x) →
    (∀ α ∈ Ioi α₀, IntegrableOn (momentDensity f b y α) (Ioo 0 y)) →
    AntitoneOn (normalizedMoment f b y) (Ioi α₀) ∧
      ConvexOn ℝ (Ioi α₀) (normalizedMoment f b y) := by
  sorry

end OMA.S_arxiv_2201_04832
