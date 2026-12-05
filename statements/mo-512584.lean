import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Parametrized initial algebras - are these definitions equivalent?

Source: https://mathoverflow.net/questions/512584 (Sambo, 24 Jun 2026).

Given a bifunctor `F : A × C ⥤ C`, the question compares two notions of
parametrized initial algebra:
(a) Pointwise: for each `a : A`, an initial algebra of the endofunctor
    `pointwiseEndofunctor F a : C ⥤ C` (`X ↦ F.obj (a, X)`).
(b) Global: an initial algebra `M` of `globalEndofunctor F : (A ⥤ C) ⥤ (A ⥤ C)`
    sending `G : A ⥤ C` to `a ↦ F.obj (a, G.obj a)`.

Notes on formalization:
- Corrects the bound-variable typo `G(X)` → `G(A)` in the source's display
  of `F̂(G)(A) = F(A, G(A))`.
- Excludes the open-ended request for standard terminology and references.
-/

namespace OMA.S_mo_512584

open CategoryTheory

/-- The pointwise endofunctor `X ↦ F(a, X)` on `C` for a fixed parameter `a : A`. -/
def pointwiseEndofunctor {A C : Type} [Category A] [Category C]
    (F : A × C ⥤ C) (a : A) : C ⥤ C where
  obj X := F.obj (a, X)
  map f := F.map (𝟙 a, f)
  map_id X := by
    change F.map (𝟙 (a, X)) = 𝟙 (F.obj (a, X))
    exact F.map_id (a, X)
  map_comp f g := by
    rw [← F.map_comp]
    simp

/-- The global endofunctor `F̂ : (A ⥤ C) ⥤ (A ⥤ C)` sending `G` to `a ↦ F(a, G(a))`. -/
def globalEndofunctor {A C : Type} [Category A] [Category C]
    (F : A × C ⥤ C) : (A ⥤ C) ⥤ (A ⥤ C) where
  obj G :=
    { obj := fun a => F.obj (a, G.obj a)
      map := fun u => F.map (u, G.map u)
      map_id := fun a => by
        rw [G.map_id]
        exact F.map_id (a, G.obj a)
      map_comp := fun {a b c} u v => by
        change F.map (u ≫ v, G.map (u ≫ v)) =
          F.map ((u, G.map u) : (a, G.obj a) ⟶ (b, G.obj b)) ≫
            F.map ((v, G.map v) : (b, G.obj b) ⟶ (c, G.obj c))
        rw [G.map_comp, ← F.map_comp]
        rfl }
  map {G H} η :=
    { app := fun a => F.map (𝟙 a, η.app a)
      naturality := fun a b u => by
        dsimp
        rw [← F.map_comp, ← F.map_comp]
        simp [η.naturality] }
  map_id G := by
    ext a
    change F.map (𝟙 (a, G.obj a)) = 𝟙 (F.obj (a, G.obj a))
    exact F.map_id (a, G.obj a)
  map_comp {G H K} η θ := by
    ext a
    change F.map (𝟙 a, η.app a ≫ θ.app a) =
      F.map ((𝟙 a, η.app a) : (a, G.obj a) ⟶ (a, H.obj a)) ≫
        F.map ((𝟙 a, θ.app a) : (a, H.obj a) ⟶ (a, K.obj a))
    rw [← F.map_comp]
    simp

/-- Restricting a global `F̂`-algebra `M` to `a : A` gives a pointwise `F(a, -)`-algebra. -/
def pointwiseAlgebra {A C : Type} [Category A] [Category C]
    (F : A × C ⥤ C) (M : Endofunctor.Algebra (globalEndofunctor F)) (a : A) :
    Endofunctor.Algebra (pointwiseEndofunctor F a) where
  a := M.a.obj a
  str := M.str.app a

theorem main :
    ∀ (A C : Type) [SmallCategory A] [SmallCategory C]
      (F : A × C ⥤ C)
      (M : Endofunctor.Algebra (globalEndofunctor F)),
      Nonempty (Limits.IsInitial M) ↔
        ∀ a : A, Nonempty (Limits.IsInitial (pointwiseAlgebra F M a)) := by
  sorry

end OMA.S_mo_512584
