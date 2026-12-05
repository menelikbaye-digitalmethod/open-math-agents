import Mathlib

/-! # Can a relationship be constructed between the Coherence space and Phase space semantics of linear logic?

Source: https://mathoverflow.net/questions/212694
-/
namespace OMA.S_mo_212694

def perp {M : Type*} [CommMonoid M] (pole A : Set M) : Set M :=
  {x | ∀ y ∈ A, x * y ∈ pole}

def Fact {M : Type*} [CommMonoid M] (pole : Set M) :=
  {A : Set M // perp pole (perp pole A) = A}

structure Coherence (W : Type*) where
  rel : W → W → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x

/-- The fact webs admit coherence structures given off the diagonal by phase
orthogonality, agreeing on every overlap via the underlying monoid elements. -/
theorem main : ∀ (M : Type*) [CommMonoid M] (pole : Set M),
    ∃ C : (A : Fact pole) → Coherence (↥A.val),
      (∀ (A : Fact pole) (x y : ↥A.val), x ≠ y →
        ((C A).rel x y ↔ x.val * y.val ∈ pole)) ∧
      (∀ (A B : Fact pole) (x y : ↥A.val) (u v : ↥B.val),
        x.val = u.val → y.val = v.val → ((C A).rel x y ↔ (C B).rel u v)) := by sorry

end OMA.S_mo_212694
