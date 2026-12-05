import Mathlib

/-! # Total Spaces of Quasicoherent Sheaves
Source: https://mathoverflow.net/questions/3315

On the spectrum of a local domain take the sheaf associated to `R ⊕ R/(t)`.
It is not locally free (over a local base, any open neighborhood of the closed
point is the whole spectrum). Nevertheless its dual gives the coordinate
algebra of the trivial affine line: the construction forgets the torsion.
-/
namespace OMA.S_mo_3315

abbrev T {R : Type*} [CommRing R] (t : R) := R ⧸ Ideal.span {t}
abbrev M {R : Type*} [CommRing R] (t : R) := R × T t

theorem main : ∀ {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (t : R), t ≠ 0 → ¬ IsUnit t →
    ¬ Module.Free R (M t) ∧
    Nonempty (SymmetricAlgebra R (Module.Dual R (M t)) ≃ₐ[R] Polynomial R) := by sorry

end OMA.S_mo_3315
