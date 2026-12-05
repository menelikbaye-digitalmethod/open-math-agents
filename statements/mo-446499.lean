import Mathlib
/-! # Describing the outer automorphism of a special unitary group in terms of the Hermitian form
https://mathoverflow.net/questions/446499

Obstruction to a construction from the form alone: already on the standard Hermitian three-space, no representative of the complex conjugation class is natural under isometries. It suffices to test naturality on special unitary isometries; even a change of representative by conjugation by an arbitrary invertible matrix is allowed.
-/
namespace OMA.S_mo_446499
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev S := Matrix.specialUnitaryGroup (Fin 3) ℂ
noncomputable def cb (a : M) : M := a.map (starRingEnd ℂ)
theorem main : ¬ ∃ (f : MulAut S) (b : Mˣ),
    (∀ x : S, (f x : M) = (b : M) * cb x * ((b⁻¹ : Mˣ) : M)) ∧
    (∀ g x : S, f (g*x*g⁻¹) = g * f x * g⁻¹) := by sorry
end OMA.S_mo_446499
