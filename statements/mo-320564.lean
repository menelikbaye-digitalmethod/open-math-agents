import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace OMA.S_mo_320564

/-- A commutative ring `A` is a Krull domain if it is an integral domain and equals
the intersection of a finite-character family of discrete valuation subrings of its
field of fractions. -/
def IsKrullDomain (A : Type*) [CommRing A] : Prop :=
  ∃ (h : IsDomain A),
    letI : IsDomain A := h
    ∃ (S : Set (Subring (FractionRing A))),
      (∀ V ∈ S, IsDiscreteValuationRing V) ∧
      (∀ x : FractionRing A,
        (∃ a : A, algebraMap A (FractionRing A) a = x) ↔ ∀ V ∈ S, x ∈ V) ∧
      (∀ a : A, a ≠ 0 →
        { V ∈ S | (algebraMap A (FractionRing A) a)⁻¹ ∉ V }.Finite)

theorem main :
    ∀ (A : Type) [CommRing A] (a b : A),
      IsKrullDomain A →
      a ≠ 0 →
      b ∉ Ideal.span {a} →
      (Ideal.span {a}).IsPrime →
      (Ideal.span {a, b}).IsPrime →
      IsKrullDomain
        (Polynomial A ⧸ Ideal.span {Polynomial.C a * Polynomial.X + Polynomial.C b}) := by
  sorry

end OMA.S_mo_320564
