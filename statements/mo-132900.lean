import Mathlib

/-! # Derived category of toroidal varieties
https://mathoverflow.net/questions/132900

The local-to-global step for a given global transform and adjoint. `P` and `Q`
are the shifted point tests, detecting isomorphisms (the morphism form of the
spanning property). Hom from such a test is computed on its chart. On the
charts the adjunction restricts to an equivalence, so its unit and counit
restrict to isomorphisms. This is the categorical content of the reduction;
it does not assert that arbitrary local functors glue.
-/
namespace OMA.S_mo_132900
open CategoryTheory

universe v u

def detects {C : Type u} [Category.{v} C] {I : Type u} (P : I → C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), (∀ i, Function.Bijective (fun g : P i ⟶ X => g ≫ f)) → IsIso f

theorem main : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
    {I J : Type u} (P : I → C) (Q : J → D) (hp : detects P) (hq : detects Q)
    (U : I → Type u) (V : J → Type u) [∀ i, Category.{v} (U i)] [∀ j, Category.{v} (V j)]
    (r : ∀ i, C ⥤ U i) (s : ∀ j, D ⥤ V j)
    (hr : ∀ i (X : C), Function.Bijective (fun g : P i ⟶ X => (r i).map g))
    (hs : ∀ j (Y : D), Function.Bijective (fun g : Q j ⟶ Y => (s j).map g))
    (F : C ⥤ D) (G : D ⥤ C) (a : F ⊣ G)
    (hu : ∀ i X, IsIso ((r i).map (a.unit.app X)))
    (hc : ∀ j Y, IsIso ((s j).map (a.counit.app Y))), F.IsEquivalence := by sorry
end OMA.S_mo_132900
