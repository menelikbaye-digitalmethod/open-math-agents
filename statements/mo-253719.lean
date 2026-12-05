import Mathlib
/-! # Subrings of rings of quotients
https://mathoverflow.net/questions/253719

A numerator-ideal parametrization for right fractions, a module-finite
Noetherianity test, and a denominator-divisibility test for equality.
-/
namespace OMA.S_mo_253719
variable {Q : Type*} [Ring Q] [IsDomain Q] (R : Subring Q) (X : Submonoid R)
def Admissible (F : X → Ideal R) : Prop :=
  (∀ x : X, x.val ∈ F x) ∧
  (∀ (x z : X) (t a : R), x.val * t = z.val → (a ∈ F x ↔ a*t ∈ F z)) ∧
  (∀ (x y u : X) (a b v : R), a ∈ F x → b ∈ F y → b*u.val = x.val*v → a*v ∈ F (y*u))
def Realizes (S : Subring Q) (F : X → Ideal R) : Prop :=
  R ≤ S ∧ ∀ (x : X) (a : R), a ∈ F x ↔ ∃ s ∈ S, s * (x.val : Q) = (a : Q)
theorem main :
    ∀ (hunit : ∀ x : X, IsUnit (x.val : Q)),
    (∀ q : Q, ∃ (x : X) (a : R), q * (x.val : Q) = (a : Q)) →
    (∀ x y : X, ∃ (z : X) (t s : R), x.val*t=z.val ∧ y.val*s=z.val) →
    (∀ (x : X) (b : R), ∃ (u : X) (v : R), b*u.val=x.val*v) →
    ((∀ F : X → Ideal R, Admissible R X F ↔ ∃! S : Subring Q, Realizes R X S F) ∧
     (∀ S : Subring Q, R ≤ S → ∃! F : X → Ideal R, Realizes R X S F)) ∧
    (∀ (S : Subring Q) (h : R ≤ S), letI := (Subring.inclusion h).toModule;
      IsNoetherianRing R → Module.Finite R S → IsNoetherianRing S ∧ IsDomain S) ∧
    (∀ (S : Subring Q) (F : X → Ideal R), Realizes R X S F →
      (S = R ↔ ∀ (x : X) (a : R), a ∈ F x → ∃ r : R, a = r*x.val)) := by sorry
end OMA.S_mo_253719
