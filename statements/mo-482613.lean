import Mathlib

/-!
# Can a function and its Fourier transform both vanish on a convex cone?

Source: https://mathoverflow.net/questions/482613
Credit: @futurum-dev

Question (MathOverflow 482613). A tempered function on `ℝ^d` is a locally integrable
function that is tempered as a distribution. Shapiro showed that a tempered function with a
spectral gap that vanishes on a major convex cone (for instance a plane cone of aperture more than `π`) is
identically zero. The question asks, for
a minor cone: can both a tempered function `f` and its Fourier transform vanish on a convex
cone with non-empty interior (without `f` being zero)?

The question does not fix the dimension `d`.

`main` states the positive answer: in some dimension `d` there are a locally integrable function
`f` on `ℝ^d`, not almost everywhere zero, whose distribution extends to a tempered distribution
`T` (so `f` is a tempered function), and a convex cone `C` with non-empty interior, such that `f`
vanishes on `C` and the Fourier transform of `f` (the tempered distribution `𝓕 T`) vanishes on
the interior of `C`. A distribution vanishes on an open set when it is zero on every test
function supported in that set.
-/

namespace OMA.S_mo_482613

open MeasureTheory SchwartzMap
open scoped FourierTransform

/-- Some non-zero tempered function `f` on some `ℝ^d` and its Fourier transform both vanish on a
convex cone with non-empty interior. -/
theorem main :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (C : ConvexCone ℝ (EuclideanSpace ℝ (Fin d))),
      LocallyIntegrable f ∧
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), HasCompactSupport φ → T φ = ∫ x, φ x * f x) ∧
      ¬ f =ᵐ[volume] 0 ∧
      (interior (C : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
      (∀ x ∈ C, f x = 0) ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        tsupport φ ⊆ interior (C : Set (EuclideanSpace ℝ (Fin d))) →
          (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ = 0 := by
  sorry

end OMA.S_mo_482613
