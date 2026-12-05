import Mathlib

/-!
# Smooth Gaussian random fields with nonanalytic sample paths

Source: https://mathoverflow.net/questions/121495

The first question asks whether, in every dimension at least one, there is a Gaussian
random field on real coordinate space whose sample paths are almost surely infinitely
differentiable and nonanalytic.

Formalization notes:
* Points of real coordinate space are functions from `Fin d` to `ℝ`.
* `IsGaussianProcess` means that every finite family of field values has a joint
  Gaussian law. The underlying probability space is existentially quantified.
* Smoothness and failure of real analyticity are properties of the whole sample
  path. They hold on a set of probability one.
-/

namespace OMA.S_mo_121495

open MeasureTheory ProbabilityTheory
open scoped ContDiff

theorem main : ∀ d : ℕ, 1 ≤ d →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : (Fin d → ℝ) → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess X P ∧
        ∀ᵐ sample ∂P, ContDiff ℝ ∞ (fun x => X x sample) ∧
          ¬ AnalyticOnNhd ℝ (fun x => X x sample) Set.univ := by
  sorry

end OMA.S_mo_121495
