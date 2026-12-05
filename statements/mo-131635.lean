import Mathlib

/-!
# Composition of spans as a morphism of profunctors

Source: https://mathoverflow.net/questions/131635

The question asks for an explicit description of the two coends used to compose
a span, a cospan, and a span. At fixed endpoints the diagrams have the shape
`A ← U → X → Z ← Y ← V → B`.

Formalization notes:
* The coend in sets is the disjoint union of its diagrams modulo the two usual
  relations moving a morphism across either intermediate object. `Slide`
  lists those generators and `Quot` identifies the diagrams accordingly.
* The normal forms have shape `A ← U → Z ← V → B`. The quotient equivalence
  sends a diagram to the normal form given by composing the two inner pairs.
* The resulting span is formed by pulling back the two arrows into `Z`.
  Naturality is stated as commutation with postcomposition at both endpoints
  on every representative of the coend.
-/

namespace OMA.S_mo_131635

universe u v

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {A A' B B' : C}

structure Ends (A B : C) where
  U : C
  Z : C
  V : C
  toA : U ⟶ A
  toB : V ⟶ B

structure Diagram (A B : C) where
  ends : Ends A B
  X : C
  Y : C
  toX : ends.U ⟶ X
  fromX : X ⟶ ends.Z
  toY : ends.V ⟶ Y
  fromY : Y ⟶ ends.Z

inductive Slide (A B : C) : Diagram A B → Diagram A B → Prop
  | left {o : Ends A B} {X X' Y : C}
      (p : o.U ⟶ X) (h : X ⟶ X') (q : X' ⟶ o.Z) (r : o.V ⟶ Y) (s : Y ⟶ o.Z) :
      Slide A B ⟨o, X, Y, p, h ≫ q, r, s⟩ ⟨o, X', Y, p ≫ h, q, r, s⟩
  | right {o : Ends A B} {X Y Y' : C}
      (p : o.U ⟶ X) (q : X ⟶ o.Z) (r : o.V ⟶ Y) (h : Y ⟶ Y') (s : Y' ⟶ o.Z) :
      Slide A B ⟨o, X, Y, p, q, r, h ≫ s⟩ ⟨o, X, Y', p, q, r ≫ h, s⟩

structure Contracted (A B : C) where
  ends : Ends A B
  left : ends.U ⟶ ends.Z
  right : ends.V ⟶ ends.Z

def Diagram.contract (d : Diagram A B) : Contracted A B :=
  ⟨d.ends, d.toX ≫ d.fromX, d.toY ≫ d.fromY⟩

def Diagram.postcompose (d : Diagram A B) (a : A ⟶ A') (b : B ⟶ B') : Diagram A' B' :=
  ⟨⟨d.ends.U, d.ends.Z, d.ends.V, d.ends.toA ≫ a, d.ends.toB ≫ b⟩,
    d.X, d.Y, d.toX, d.fromX, d.toY, d.fromY⟩

structure Span (A B : C) where
  obj : C
  left : obj ⟶ A
  right : obj ⟶ B

def Span.postcompose (s : Span A B) (a : A ⟶ A') (b : B ⟶ B') : Span A' B' :=
  ⟨s.obj, s.left ≫ a, s.right ≫ b⟩

noncomputable def Contracted.pullbackSpan [HasPullbacks C] (d : Contracted A B) : Span A B :=
  ⟨pullback d.left d.right, pullback.fst _ _ ≫ d.ends.toA, pullback.snd _ _ ≫ d.ends.toB⟩

theorem main : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C],
    ∃ e : ∀ A B : C, Quot (Slide A B) ≃ Contracted A B,
      (∀ (A B : C) (d : Diagram A B), e A B (Quot.mk _ d) = d.contract) ∧
      ∀ (A A' B B' : C) (a : A ⟶ A') (b : B ⟶ B') (d : Diagram A B),
        (e A' B' (Quot.mk _ (d.postcompose a b))).pullbackSpan =
          (e A B (Quot.mk _ d)).pullbackSpan.postcompose a b := by
  sorry

end OMA.S_mo_131635
