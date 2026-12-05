import Mathlib

/-!
# Formally étale deformations of algebras

Source: https://mathoverflow.net/questions/205879

The first question asks whether a formally étale flat lift of an algebra over the residue field
of a local Artinian ring is isomorphic to every flat lift over that ring. The second asks for
the analogous uniqueness in Kato's setting, where the base is the quotient by a nilpotent
ideal and the Frobenius square of the special-fiber algebra is a pushout.

Formalization notes
* For a base ring A and an ideal I, the special fiber of B is B modulo the extension of I,
  canonically the same A/I-algebra as the tensor product of B with A/I over A.
* The Frobenius hypothesis of the second question is the cocartesian square in commutative
  rings specified in the author's source comment. The bottom map is required to act by p-th
  powers also when the special fiber is the zero ring.
* The conclusion in each case is existence of an isomorphism of A-algebras. A disproof would
  exhibit two lifts as in one of the questions that are not isomorphic over A.
-/

namespace OMA.S_mo_205879

universe u

/-- Flatness over the base together with identification of the special fiber. -/
def IsFlatLift {A B S : Type*} [CommRing A] [CommRing B] [CommRing S] [Algebra A B]
    (I : Ideal A) [Algebra (A ⧸ I) S] : Prop :=
  letI : Algebra (A ⧸ I) (B ⧸ Ideal.map (algebraMap A B) I) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  Module.Flat A B ∧ Nonempty ((B ⧸ Ideal.map (algebraMap A B) I) ≃ₐ[A ⧸ I] S)

def firstQuestion : Prop :=
  ∀ (A B C S : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [CommRing C] [CommRing S] [Algebra A B] [Algebra A C]
    [Algebra (A ⧸ IsLocalRing.maximalIdeal A) S],
    Algebra.FormallyEtale A B →
    IsFlatLift (B := B) (S := S) (IsLocalRing.maximalIdeal A) →
    IsFlatLift (B := C) (S := S) (IsLocalRing.maximalIdeal A) →
    Nonempty (B ≃ₐ[A] C)

def secondQuestion : Prop :=
  ∀ (A B C S : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing S]
    [Algebra A B] [Algebra A C] (I : Ideal A) [Algebra (A ⧸ I) S]
    (p : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p],
    IsNilpotent I → Module.Flat (A ⧸ I) S →
    (∃ F : S →+* S, (∀ x : S, F x = x ^ p) ∧
      CategoryTheory.IsPushout
        (CommRingCat.ofHom (frobenius (A ⧸ I) p))
        (CommRingCat.ofHom (algebraMap (A ⧸ I) S))
        (CommRingCat.ofHom (algebraMap (A ⧸ I) S))
        (CommRingCat.ofHom F)) →
    Algebra.FormallyEtale A B → IsFlatLift (B := B) (S := S) I →
    IsFlatLift (B := C) (S := S) I → Nonempty (B ≃ₐ[A] C)

theorem main : firstQuestion ∧ secondQuestion := by
  sorry

end OMA.S_mo_205879
