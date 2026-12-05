import Mathlib

/-! # Formalization and set-theoretic issues in the definition a functor category
https://mathoverflow.net/questions/316238
-/
namespace OMA.S_mo_316238
open CategoryTheory
universe u
abbrev Z := ZFSet.{u}
/-- Grothendieck closure, including unions of families indexed by members of U
(the index set is presented by an injective enumeration). -/
structure UniverseClosed (U : Z.{u}) : Prop where
  trans : ∀ {a b : Z}, a ∈ b → b ∈ U → a ∈ U
  doubleton : ∀ {a b : Z}, a ∈ U → b ∈ U → ({a,b} : Z) ∈ U
  power : ∀ {a : Z}, a ∈ U → a.powerset ∈ U
  unions : ∀ {I : Type u} (e : I ↪ Z) (f : I → Z), ZFSet.range e ∈ U → (∀ i, f i ∈ U) → ZFSet.iUnion f ∈ U
abbrev Arr (C : Type u) [Category.{u} C] := Σ X Y : C, X ⟶ Y
structure Labels (C : Type u) [Category.{u} C] where
  obj : C ↪ Z.{u}
  arr : Arr C ↪ Z.{u}
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
noncomputable def graph {I : Type u} (e f : I → Z.{u}) : Z := ZFSet.range fun i => (e i).pair (f i)
noncomputable def objCode (c : Labels C) (d : Labels D) (F : C ⥤ D) : Z :=
  (graph c.obj (fun X => d.obj (F.obj X))).pair (graph c.arr (fun a => d.arr ⟨_, _, F.map a.2.2⟩))
noncomputable def homCode (c : Labels C) (d : Labels D) {F G : C ⥤ D} (t : F ⟶ G) : Z :=
  (objCode c d F).pair ((objCode c d G).pair (graph c.obj (fun X => d.arr ⟨_, _, t.app X⟩)))
/-- The codes uniquely label the ordinary functor category (so all category
operations transport), and have literal, not merely cardinal, smallness. -/
theorem main : ∀ (U : Z.{u}), UniverseClosed U → ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (c : Labels C) (d : Labels D), ZFSet.range c.obj ∈ U → ZFSet.range c.arr ∈ U →
    (∀ Y, d.obj Y ∈ U) → (∀ Y Y' : D, ZFSet.range (fun f : Y ⟶ Y' => d.arr ⟨Y,Y',f⟩) ∈ U) →
    Function.Injective (objCode c d) ∧ (∀ F, objCode c d F ∈ U) ∧
    ∀ F G : C ⥤ D, Function.Injective (@homCode C D _ _ c d F G) ∧
      ZFSet.range (@homCode C D _ _ c d F G) ∈ U := by sorry
end OMA.S_mo_316238
