import Mathlib

/-! # Connectedness for stacks
https://mathoverflow.net/questions/342818

Negative answer, by representable stacks. An affine scheme `Spec A` represents a
stack (for either subcanonical topology in the question); its value on `Spec R`
is the discrete groupoid on `A →ₐ[k] R`. Factorization through an `S`-point is
composition of algebra maps in the opposite direction to the scheme maps.
-/
namespace OMA.S_mo_342818
open CategoryTheory

/-- Isomorphism classes of objects in a groupoid. -/
def isoClasses (G : Type*) [Groupoid G] : Setoid G where
  r x y := Nonempty (x ≅ y)
  iseqv := ⟨fun x => ⟨Iso.refl x⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- Over every field, even among affine representable stacks there is a
counterexample to identification in the set of isomorphism classes. -/
theorem main : ∀ (k : Type) [Field k],
    ∃ (A S R : Type) (_ : CommRing A) (_ : CommRing S) (_ : CommRing R)
      (_ : Algebra k A) (_ : Algebra k S) (_ : Algebra k R),
      ConnectedSpace (PrimeSpectrum S) ∧
      ∃ (f : A →ₐ[k] S) (u v : S →ₐ[k] R),
        Quotient.mk (isoClasses (Discrete (A →ₐ[k] R))) (Discrete.mk (u.comp f)) ≠
        Quotient.mk (isoClasses (Discrete (A →ₐ[k] R))) (Discrete.mk (v.comp f)) := by sorry
end OMA.S_mo_342818
