import Mathlib

/-!
# One seminorm and integrated representations

MathOverflow 85743, https://mathoverflow.net/questions/85743.

The first question asks whether absolute integrability in one seminorm of a
Fréchet representation suffices for the integrated operator to exist.
Test this claim for the unimodular Lie group of real translations acting
smoothly on the complex Fréchet space ℂ × ℂ.
-/

namespace OMA.S_mo_85743

open MeasureTheory
open scoped ContDiff

theorem main :
    ∀ (π : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      (∀ v, π 0 v = v) →
      (∀ s t v, π (s + t) v = π s (π t v)) →
      (∀ v, ContDiff ℝ ∞ (fun t ↦ π t v)) →
      ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      ∀ (v : ℂ × ℂ) (p : Seminorm ℂ (ℂ × ℂ)), p ≠ 0 → Continuous p →
      Integrable (fun t ↦ p (f t • π t v)) volume →
      Integrable (fun t ↦ f t • π t v) volume := by
  sorry

end OMA.S_mo_85743
