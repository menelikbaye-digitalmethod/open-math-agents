import Mathlib

/-! # Classification of local and semi-local rings in function fields
Source: https://mathoverflow.net/questions/206692

An examples answer: for every domain inside its fraction field and every
nonempty finite set of maximal ideals, the ring of fractions whose denominators
avoid those ideals is a semilocal subring. Its maximal ideals correspond exactly
to the specified ideals. This applies in particular to the coordinate ring
k[t] of the affine line and any finite collection of its points.
-/
namespace OMA.S_mo_206692

theorem main :
    ∀ (A F : Type) [CommRing A] [IsDomain A] [Field F] [Algebra A F]
      [IsFractionRing A F] (s : Finset (Ideal A)), s.Nonempty →
      (∀ m ∈ s, Ideal.IsMaximal m) →
      ∃ (R : Subalgebra A F) (e : s → Ideal R),
        (∀ x : F, x ∈ R ↔ ∃ a b : A, (∀ m ∈ s, b ∉ m) ∧
          x = algebraMap A F a / algebraMap A F b) ∧
        Function.Injective e ∧
        (∀ M : Ideal R, M.IsMaximal ↔ ∃ i : s, e i = M) ∧
        (∀ i : s, Ideal.comap (algebraMap A R) (e i) = i.val) := by sorry

end OMA.S_mo_206692
