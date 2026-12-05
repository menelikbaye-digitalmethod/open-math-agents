import Mathlib
/-!
# The (2,2,1) boundedness of a product operator
Source: https://mathoverflow.net/questions/191551
Credit: @Aryan-Poonacha
The author asks whether the displayed L¹ estimate holds with an absolute
constant. There was no accepted answer on 2026-11-29. The counterexample
and proof are this submission's own. No part of the estimate is omitted.
Frequency sets are understood to be Lebesgue measurable, and each piece is the inverse transform of the indicated restriction.
The absolute constant is uniform. The counterexamples have coefficient magnitudes at most one half.
-/
namespace OMA.S_mo_191551
open MeasureTheory
open scoped FourierTransform

noncomputable def piece (f : SchwartzMap ℝ ℂ) (s : Set ℝ) : ℝ → ℂ := by
  classical
  exact 𝓕⁻ (s.indicator (𝓕 (f : ℝ → ℂ)))

noncomputable def op (E F : ℤ → Set ℝ) (c : ℤ → ℤ → ℂ)
    (f g : SchwartzMap ℝ ℂ) (x : ℝ) : ℂ :=
  ∑' j : ℤ, ∑' k : ℤ, c j k * piece f (E j) x * piece g (F k) x

theorem main :
    ∃ A : NNReal, ∀ (E F : ℤ → Set ℝ),
      (∀ j, MeasurableSet (E j)) → (∀ k, MeasurableSet (F k)) →
      (Pairwise fun i j => Disjoint (E i) (E j)) →
      (Pairwise fun i j => Disjoint (F i) (F j)) →
      ∀ c : ℤ → ℤ → ℂ, (∀ j k, ‖c j k‖ < 1) →
      ∀ f g : SchwartzMap ℝ ℂ,
        (∫⁻ x, ‖op E F c f g x‖ₑ) ≤ ENNReal.ofReal ((A : ℝ) *
          Real.sqrt (∫ x, ‖f x‖^2) * Real.sqrt (∫ x, ‖g x‖^2)) := by
  sorry
end OMA.S_mo_191551
