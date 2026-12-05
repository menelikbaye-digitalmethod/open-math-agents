import Mathlib

/-!
# Chain rule for distributional derivative

Source: https://mathoverflow.net/questions/171704

Let `a < b`, let `f : ℝ → ℝ` be differentiable with bounded derivative, and let
`u, u' : ℝ → ℝ` be integrable on `(a, b)` such that `u'` is the distributional derivative
of `u` on `(a, b)`, i.e.
  `∫ t in Set.Ioo a b, u t * deriv φ t = - ∫ t in Set.Ioo a b, u' t * φ t`
for every smooth compactly supported test function `φ : ℝ → ℝ` with `tsupport φ ⊆ Set.Ioo a b`.
Then `f ∘ u` has distributional derivative `(deriv f ∘ u) * u'` on `(a, b)`:
  `∫ t in Set.Ioo a b, f (u t) * deriv φ t = - ∫ t in Set.Ioo a b, (deriv f (u t) * u' t) * φ t`
for every smooth compactly supported test function `φ` with `tsupport φ ⊆ Set.Ioo a b`.
-/

namespace OMA.S_mo_171704

open MeasureTheory
open scoped ContDiff

theorem main :
    ∀ (a b : ℝ), a < b →
    ∀ (f : ℝ → ℝ), Differentiable ℝ f → (∃ M : ℝ, ∀ x : ℝ, |deriv f x| ≤ M) →
    ∀ (u u' : ℝ → ℝ), IntegrableOn u (Set.Ioo a b) volume → IntegrableOn u' (Set.Ioo a b) volume →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, u t * deriv φ t = - ∫ t in Set.Ioo a b, u' t * φ t) →
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, f (u t) * deriv φ t =
        - ∫ t in Set.Ioo a b, (deriv f (u t) * u' t) * φ t := by
  sorry

end OMA.S_mo_171704
