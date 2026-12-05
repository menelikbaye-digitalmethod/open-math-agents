import Mathlib

/-!
# When UFD implies PID

Source: https://mathoverflow.net/questions/99238
Credit: @JeremyDevs

Question (MathOverflow 99238, 2012). The asker states the following theorem and asks for a
reference (and whether the UFD hypothesis can be dropped):

Theorem. Let `R` be a commutative UFD with field of fractions `F`. Suppose that for any subring
`S` of `F` that properly includes `R`, there is some non-unit of `R` that becomes invertible in
`S`. Then `R` is a PID.

`main` states this theorem.

Conventions:
* `R` is a commutative domain with `UniqueFactorizationMonoid R`; its field of fractions is
  `FractionRing R`.
* A subring of `F` including `R` is an `R`-subalgebra `S` of `FractionRing R`; it properly
  includes `R` exactly when `S ≠ ⊥` (the bottom subalgebra is the image of `R`).
* "Some non-unit `r` of `R` becomes invertible in `S`" is `¬ IsUnit r ∧ IsUnit (algebraMap R S r)`.
* "PID" is `IsPrincipalIdealRing R` (`R` is already a domain).
* The reference request and the follow-up about dropping the UFD hypothesis are not formalized.
-/

namespace OMA.S_mo_99238

/-- A commutative UFD such that every subring of its fraction field properly containing it makes
some non-unit invertible is a principal ideal domain. -/
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R],
    (∀ S : Subalgebra R (FractionRing R), S ≠ ⊥ →
      ∃ r : R, ¬ IsUnit r ∧ IsUnit (algebraMap R S r)) →
    IsPrincipalIdealRing R := by
  sorry

end OMA.S_mo_99238
