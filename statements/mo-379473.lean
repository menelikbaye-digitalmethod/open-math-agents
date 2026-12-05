import Mathlib

/-! Source: https://mathoverflow.net/questions/379473 -/

namespace OMA.S_mo_379473

open CategoryTheory

/-- An object of the groupoid fiber of the diagonal over (x,y). -/
structure DiagonalFiber {C : Type} [Category C] (x y : C) where
  obj : C
  left : obj ≅ x
  right : obj ≅ y

/-- A change of the intermediate object that respects both legs. -/
def Compatible {C : Type} [Category C] {x y : C}
    (p q : DiagonalFiber x y) (a : p.obj ≅ q.obj) : Prop :=
  a.trans q.left = p.left ∧ a.trans q.right = p.right

def restrictFiber {C D : Type} [Category C] [Category D] (F : C ⥤ D)
    {x y : C} (p : DiagonalFiber x y) : DiagonalFiber (F.obj x) (F.obj y) :=
  ⟨F.obj p.obj, F.mapIso p.left, F.mapIso p.right⟩

/-- The fiber is equivalent to the discrete groupoid of isomorphisms.
The equivalence is natural under pullback functors between fibers of a stack. -/
theorem main :
    (∀ {C : Type} [Category C] (x y : C) (f : x ≅ y),
      (∃ p : DiagonalFiber x y, p.left.symm.trans p.right = f) ∧
      ∀ p q : DiagonalFiber x y,
        (p.left.symm.trans p.right = q.left.symm.trans q.right) ↔
          ∃! a : p.obj ≅ q.obj, Compatible p q a) ∧
    (∀ {C D : Type} [Category C] [Category D] (F : C ⥤ D) {x y : C}
      (p : DiagonalFiber x y),
      F.mapIso (p.left.symm.trans p.right) =
        (restrictFiber F p).left.symm.trans (restrictFiber F p).right) := by sorry

end OMA.S_mo_379473
