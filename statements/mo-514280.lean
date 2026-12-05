import Mathlib

/-!
# Right Kan extension along the semi-simplex inclusion preserves the Segal condition

Source: https://mathoverflow.net/questions/514280

The question asks how the inclusion $J : \Delta_{\mathrm{inj}} \to \Delta$
accounts for the right adjoint to the forgetful functor from categories to
semicategories. The answer uses the fact that right Kan extension along $J^{op}$
preserves the Segal condition.

Formalization notes:
* A semicategory has objects, arrows, and associative composition. Its
  semisimplicial nerve records one arrow for each strictly increasing pair of
  vertices, with the composition equation for every strictly increasing triple.
* Mathlib supplies the inclusion `SemiSimplexCategory.toSimplexCategory` and
  the strict Segal condition for set-valued simplicial objects.
* `main` states the Segal preservation assertion for the right Kan extension
  of the semisimplicial nerve of an arbitrary semicategory. A disproof would
  give a semicategory for which some spine lacks a unique filling in that
  right Kan extension.
-/

open CategoryTheory Opposite

universe u

namespace OMA.S_mo_514280

structure Semicategory where
  Obj : Type u
  Hom : Obj → Obj → Type u
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

structure SemiSimplex (C : Semicategory.{u}) (n : ℕ) where
  vertex : Fin (n + 1) → C.Obj
  edge : ∀ {i j : Fin (n + 1)}, i < j → C.Hom (vertex i) (vertex j)
  triangle : ∀ {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k),
    C.comp (edge hij) (edge hjk) = edge (hij.trans hjk)

def SemiSimplex.restrict {C : Semicategory.{u}} {m n : ℕ}
    (f : Fin (m + 1) ↪o Fin (n + 1)) (x : SemiSimplex C n) : SemiSimplex C m where
  vertex i := x.vertex (f i)
  edge h := x.edge (f.strictMono h)
  triangle hij hjk := x.triangle (f.strictMono hij) (f.strictMono hjk)

def semiNerve (C : Semicategory.{u}) : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := SemiSimplex C n.unop.len
  map f := ↾fun x => x.restrict (SemiSimplexCategory.homEquiv f.unop)
  map_id := by intro n; ext x; cases x; rfl
  map_comp := by
    intro X Y Z f g
    ext x
    change x.restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) =
      (x.restrict (SemiSimplexCategory.homEquiv f.unop)).restrict
        (SemiSimplexCategory.homEquiv g.unop)
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

theorem main : ∀ C : Semicategory.{u},
    SSet.IsStrictSegal ((SemiSimplexCategory.toSimplexCategory.op.ran (H := Type u)).obj (semiNerve C)) := by
  sorry

end OMA.S_mo_514280
