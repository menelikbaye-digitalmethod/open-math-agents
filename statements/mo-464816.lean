import Mathlib

/-! # When are topoi of coalgebras atomic?
https://mathoverflow.net/questions/464816

Sufficient condition for both morphisms: the base is Set and the comonad is
coinduction `T X = H → X` for a group H (evaluation at 1 and precomposition
with multiplication). We use the concrete Eilenberg–Moore presentation.
The forgetful and constant (trivial structure) inverse images preserve finite
limits, which are computed on sets. The logicality assertion below is in
power-object form: the ordinary powerset lifts to a power object, with ordinary
membership, and for a constant object its lifted structure is constant again.
Subobjects of a coalgebra are subsets closed under its structure maps.
-/
namespace OMA.S_mo_464816
universe u
structure Coalg (H X : Type u) [Group H] where
  run : X → H → X
  counit : ∀ x, run x 1 = x
  comult : ∀ x a b, run (run x a) b = run x (a*b)

def Trivial (H X : Type u) [Group H] : Coalg H X where
  run x _ := x
  counit _ := rfl
  comult _ _ _ := rfl

def Hom {H X Y : Type u} [Group H] (A : Coalg H X) (B : Coalg H Y) (f : X → Y) :=
  ∀ x h, f (A.run x h) = B.run (f x) h

def Closed {H Z X : Type u} [Group H] (B : Coalg H Z) (A : Coalg H X) (R : Z → X → Prop) :=
  ∀ z x h, R z x → R (B.run z h) (A.run x h)

theorem main : ∀ (H : Type u) [Group H] (X : Type u) (A : Coalg H X),
    ∃ P : Coalg H (Set X),
      Closed P A (fun s x => x ∈ s) ∧
      (∀ (Z : Type u) (B : Coalg H Z) (R : Z → X → Prop), Closed B A R →
        ∃! f : Z → Set X, Hom B P f ∧ ∀ z x, R z x ↔ x ∈ f z) ∧
      (A = Trivial H X → P = Trivial H (Set X)) := by sorry
end OMA.S_mo_464816
