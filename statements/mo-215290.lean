import Mathlib

/-! # Generic triviality of G-bundles
Source: https://mathoverflow.net/questions/215290

An algebraic analogue extending the GLₙ case: over an integral affine base of
any dimension, a finitely presented module gives a trivial vector bundle on a
dense principal open. This allows modules which are not vector bundles on the
whole base and needs no algebraic closedness assumption. For a vector bundle,
a basis on this open trivializes its principal GLₙ-bundle of frames.
-/
namespace OMA.S_mo_215290

theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M],
    ∃ f : R, f ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ∧
      ∃ n : ℕ, Nonempty (LocalizedModule.Away f M ≃ₗ[Localization.Away f]
        (Fin n → Localization.Away f)) := by
  sorry

end OMA.S_mo_215290
