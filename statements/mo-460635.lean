import Mathlib

/-!
# Existence and explicit descriptions for left and right Kan extensions and lifts in bicategories of spans
Source: https://mathoverflow.net/questions/460635

Left extensions and lifts fail in Span_Type, by the empty span on 1.
For the right constructions we use the slice model of span hom-categories:
`Span_C(X,Y) = Over (X × Y)`. A span with legs l:S→X, r:S→Y
acts on these hom-categories by the pullback-and-sum functors below.
The formulas proved give Ran and Rift for every such span in every
category with pullbacks and binary products, whenever the indicated
pullback has a dependent-product right adjoint (in particular in an LCCC).

For Ran along (l,r), the explicit formula is Π_(r×id) (l×id)*.
For Rift along (l,r), the explicit formula is Π_(id×l) (id×r)*.
The adjunctions in the theorem are their full universal properties.
-/
namespace OMA.S_mo_460635
open CategoryTheory CategoryTheory.Limits

structure Span (X Y : Type) where
  apex : Type
  left : apex → X
  right : apex → Y

def comp {X Y Z : Type} (S : Span X Y) (T : Span Y Z) : Span X Z where
  apex := {p : S.apex × T.apex // S.right p.1 = T.left p.2}
  left := fun p => S.left p.1.1
  right := fun p => T.right p.1.2

def Cell {X Y : Type} (S T : Span X Y) : Prop :=
  ∃ k : S.apex → T.apex,
    (∀ x, S.left x = T.left (k x)) ∧
    (∀ x, S.right x = T.right (k x))

def identity (X : Type) : Span X X where
  apex := X
  left := id
  right := id

def empty : Span Unit Unit where
  apex := Empty
  left := Empty.elim
  right := Empty.elim

/-- Span hom-categories in the slice model. Objects are apices over X×Y;
morphisms are maps of apices commuting with the two legs. -/
abbrev SpanHom {C : Type} [Category C] [HasBinaryProducts C] (X Y : C) :=
  Over (X ⨯ Y)

/-- Precomposition by X←S→Y in the slice model of spans.  The pullback
apex consists of a point of S and a point of the input span over Y×Z
whose Y coordinates agree; its output coordinates are l(s) and z. -/
noncomputable def precomp {C : Type} [Category C] [HasPullbacks C]
    [HasBinaryProducts C] {S X Y : C} (l : S ⟶ X) (r : S ⟶ Y) (Z : C) :
    SpanHom Y Z ⥤ SpanHom X Z :=
  Over.pullback (prod.map r (𝟙 Z)) ⋙ Over.map (prod.map l (𝟙 Z))

/-- Postcomposition by X←S→Y. This time the common coordinate is X. -/
noncomputable def postcomp {C : Type} [Category C] [HasPullbacks C]
    [HasBinaryProducts C] {S X Y : C} (l : S ⟶ X) (r : S ⟶ Y) (Z : C) :
    SpanHom Z X ⥤ SpanHom Z Y :=
  Over.pullback (prod.map (𝟙 Z) l) ⋙ Over.map (prod.map (𝟙 Z) r)

theorem main :
    (¬ (∀ (X Y Z : Type) (f : Span X Y) (h : Span X Z),
      ∃ L : Span Y Z, Cell h (comp f L))) ∧
    (¬ (∀ (X Y Z : Type) (f : Span Y Z) (h : Span X Z),
      ∃ L : Span X Y, Cell h (comp L f))) ∧
    (∀ (C : Type) [Category C] [HasPullbacks C] [HasBinaryProducts C]
      (S X Y Z : C) (l : S ⟶ X) (r : S ⟶ Y)
      (PiR : Over (S ⨯ Z) ⥤ Over (Y ⨯ Z))
      (PiL : Over (Z ⨯ S) ⥤ Over (Z ⨯ X)),
      Nonempty (Over.pullback (prod.map r (𝟙 Z)) ⊣ PiR) →
      Nonempty (Over.pullback (prod.map (𝟙 Z) l) ⊣ PiL) →
      Nonempty (precomp l r Z ⊣
        (Over.pullback (prod.map l (𝟙 Z)) ⋙ PiR)) ∧
      Nonempty (postcomp l r Z ⊣
        (Over.pullback (prod.map (𝟙 Z) r) ⋙ PiL))) := by
  sorry
end OMA.S_mo_460635
