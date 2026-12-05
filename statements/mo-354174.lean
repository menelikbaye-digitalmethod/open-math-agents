import Mathlib
/-! # Lifting a Frobenius endomorphism under an étale morphism
Source: https://mathoverflow.net/questions/354174

The affine étale lifting assertion, for an arbitrary base ring (in particular a
polynomial ring over Z/p²). A chosen base endomorphism is required to reduce to
Frobenius after mapping to the special fiber of the chart. The lift is unique
when required to lie over that endomorphism.
-/
namespace OMA.S_mo_354174
theorem main : ∀ (p : ℕ) [Fact p.Prime] (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Etale R A], (p : A)^2 = 0 →
    ∀ (F : R →+* R),
    (∀ r : R, Ideal.Quotient.mk (Ideal.span {(p : A)})
      (algebraMap R A (F r)) = Ideal.Quotient.mk (Ideal.span {(p : A)})
      ((algebraMap R A r)^p)) →
    ∃! G : A →+* A,
      (∀ r : R, G (algebraMap R A r) = algebraMap R A (F r)) ∧
      (∀ a : A, Ideal.Quotient.mk (Ideal.span {(p : A)}) (G a) =
        Ideal.Quotient.mk (Ideal.span {(p : A)}) (a^p)) := by sorry
end OMA.S_mo_354174
