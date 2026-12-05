import Mathlib

namespace OMA.S_mo_275274

open Polynomial

/-- The Fourier matrix of a perfect bicharacter in additive notation. -/
noncomputable def fourier {A : Type*} [AddCommGroup A] [Fintype A]
    (q : A ≃+ AddChar A ℂ) : Matrix A A ℂ :=
  fun a b => q a b / (Real.sqrt (Fintype.card A) : ℂ)

theorem main : ∀ (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ),
    ∑ a : A, q a a = (Real.sqrt (Fintype.card A) : ℂ) *
      ∑ z ∈ nthRootsFinset (2 * (Fintype.card A).factorial) (1 : ℂ),
        (rootMultiplicity z (fourier q).charpoly : ℂ) * z := by
  sorry

end OMA.S_mo_275274
