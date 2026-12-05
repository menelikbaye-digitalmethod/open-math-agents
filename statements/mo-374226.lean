import Mathlib
/-! # Creation and annihilation operators as operator-valued distributions
https://mathoverflow.net/questions/374226

The test-function convention is independent of the operator domain: V denotes
the target (e.g. operators on the common test domain with weak topology).
Continuous conjugate-linear smearings correspond reversibly to linear
operator-valued tempered distributions by conjugating the test function.
-/
namespace OMA.S_mo_374226
abbrev Test := SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V],
    ∃ C : Test →L⋆[ℂ] Test, (∀ h x, C h x = star (h x)) ∧
      Function.Involutive C ∧
      ∃ e : (Test →L⋆[ℂ] V) ≃ (Test →L[ℂ] V),
        (∀ a h, e a h = a (C h)) ∧ (∀ a h, e a (C h) = a h) := by sorry
end OMA.S_mo_374226
