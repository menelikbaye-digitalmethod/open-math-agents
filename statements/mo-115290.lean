import Mathlib

/-! # Jacobians for arithmetic curves

Source: https://mathoverflow.net/questions/115290

The ideal-class analogue for an affine arithmetic curve Spec R is ClassGroup R.
It parametrizes nonzero ideals modulo principal rescaling (equivalently,
invertible fractional ideals modulo principal fractional ideals). This is an
ideal-class analogue, not an assertion of existence of an abelian variety.
The parametrization below is surjective and identifies exactly ideals that
agree after multiplication by nonzero principal ideals. For Spec ℤ the
parameter group is a singleton.
-/
namespace OMA.S_mo_115290

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R],
      ∃ cl : nonZeroDivisors (Ideal R) →* ClassGroup R,
        Function.Surjective cl ∧
        ∀ (I J : nonZeroDivisors (Ideal R)), cl I = cl J ↔
          ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧
            Ideal.span {x} * (I : Ideal R) = Ideal.span {y} * (J : Ideal R)) ∧
    (∀ c : ClassGroup ℤ, c = 1) := by sorry

end OMA.S_mo_115290
