import Mathlib

/-!
# Measuring distance between probability measures only at the tail

Source: https://mathoverflow.net/questions/103199
Credit: @harryxo

For positive real random variables with densities, the question proposes the tail distance
given by integrating the absolute difference of the two densities from a threshold
`τ > 0` to infinity. Can this serve as a distance based only on the tail?

`main` states that the proposed formula is the metric distance between the restricted
densities, and that distinct full distributions can have tail distance zero at every
positive choice of threshold (with a pair chosen for that threshold).

Formalization notes:
* `Density` represents a nonnegative integrable function of integral one on the positive real
  ray with Lebesgue measure. Equality of the represented densities is almost-everywhere equality
  on that ray. Values at and below zero play no role.
* The tail uses Lebesgue measure restricted to `Ioi τ`. Adding the single endpoint would not
  change the integral.
* `Lp ℝ 1 (volume.restrict (Ioi τ))` identifies densities that agree almost everywhere on the
  tail and gives their classes a metric. The map in `main` sends each density to its own tail
  class, and the distance formula uses exactly the integral proposed in the question.
* The counterexample to separation on full distributions is part of the affirmative answer:
  the formula defines a metric for the tail classes and a pseudometric for the full densities.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_103199

/-- A probability density on the positive real ray. -/
def Density :=
  {f : ℝ → ℝ // IntegrableOn f (Ioi (0 : ℝ)) ∧
    (∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f x) ∧
    (∫ x in Ioi (0 : ℝ), f x) = 1}

/-- The tail integral of the absolute difference of two densities. -/
noncomputable def partialVariation (τ : ℝ) (f g : Density) : ℝ :=
  ∫ x in Ioi τ, |f.val x - g.val x|

theorem main : ∀ τ : ℝ, 0 < τ →
    (∃ tail : Density → Lp ℝ 1 (volume.restrict (Ioi τ)),
      (∀ f, (tail f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi τ)] f.val) ∧
      (∀ f g, dist (tail f) (tail g) = partialVariation τ f g)) ∧
    ∃ f g : Density, ¬ (f.val =ᵐ[volume.restrict (Ioi (0 : ℝ))] g.val) ∧
      partialVariation τ f g = 0 := by
  sorry

end OMA.S_mo_103199
