import Mathlib

namespace OMA.S_mo_300245

/-- Membership in the t-closure, using a finite generating set for the v-closure test.
The pair a,b represents the fraction a/b in the colon ideal of the finite set. -/
def tMem {R : Type} [CommRing R] (I : Ideal R) (x : R) : Prop :=
  ∃ s : Finset R, (∀ y ∈ s, y ∈ I) ∧
    ∀ a b : R, b ≠ 0 → (∀ y ∈ s, b ∣ a * y) → b ∣ a * x

def tEquals {R : Type} [CommRing R] (I J : Ideal R) : Prop :=
  ∀ x : R, tMem I x ↔ x ∈ J

/-- Integral representatives of the t-invertible fractional t-ideals.
Clearing denominators in a t-inverse makes the t-product principal. -/
abbrev TInvIdeal (R : Type) [CommRing R] :=
  {I : Ideal R // I ≠ ⊥ ∧ tEquals I I ∧
    ∃ J : Ideal R, ∃ d : R, d ≠ 0 ∧ tEquals (I * J) (Ideal.span {d})}

def sameClass {R : Type} [CommRing R] (I J : TInvIdeal R) : Prop :=
  ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I.val = Ideal.span {b} * J.val

def TClass (R : Type) [CommRing R] :=
  Quot (@sameClass R _)

/-- The graph of multiplication is the t-closure of the product of representatives. -/
def classProduct {R : Type} [CommRing R] (x y z : TClass R) : Prop :=
  ∃ I J K : TInvIdeal R, Quot.mk _ I = x ∧ Quot.mk _ J = y ∧ Quot.mk _ K = z ∧
    tEquals (I.val * J.val) K.val

structure TClassIso (R S : Type) [CommRing R] [CommRing S] where
  toEquiv : TClass R ≃ TClass S
  map_mul_iff : ∀ x y z, classProduct x y z ↔
    classProduct (toEquiv x) (toEquiv y) (toEquiv z)

/-- An abstract t-class group isomorphism can coexist with failure of integral closedness. -/
theorem main :
    ∃ (R : Type) (ring : CommRing R),
      letI := ring
      ∃ _ : IsDomain R,
        ¬ IsIntegrallyClosed R ∧ Nonempty (TClassIso R (Polynomial R)) := by sorry

end OMA.S_mo_300245
