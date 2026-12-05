import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# MathOverflow 444518

Is the category of 2-categories, normal lax functors and lax natural transformations
cartesian closed? Given 2-categories `C, D`, let `Fun(C, D)` be the 2-category of normal
(identity-preserving) lax functors and lax natural transformations. Does the canonical normal
lax functor `Fun(C, D) × C → D` induce for every 2-category `B` an equivalence
`Fun(B, Fun(C, D)) ≃ Fun(B × C, D)`?
-/

namespace OMA.S_mo_444518

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Lax.LaxTrans
open scoped CategoryTheory.Lax.LaxTrans.LaxFunctor

/-- The bicategory of normal (strictly unitary) lax functors `X → Y`, lax natural
transformations, and modifications. -/
abbrev Fun₂ (X Y : Type) [Bicategory.{0, 0} X] [Bicategory.{0, 0} Y] : Type :=
  Bicategory.InducedBicategory (X ⥤ᴸ Y)
    (StrictlyUnitaryLaxFunctor.toLaxFunctor (B := X) (C := Y))

section Eval

private def evalMap {C D : Type} [Bicategory.{0, 0} C] [Bicategory.{0, 0} D]
    {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
    (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (f : x ⟶ y) :
    F.obj x ⟶ G.obj y :=
  F.map f ≫ η.app y

private def evalMap₂ {C D : Type} [Bicategory.{0, 0} C] [Bicategory.{0, 0} D]
    {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
    {η η' : F.toLaxFunctor ⟶ G.toLaxFunctor} {f f' : x ⟶ y}
    (m : η ⟶ η') (α : f ⟶ f') :
    evalMap η f ⟶ evalMap η' f' :=
  (F.map₂ α ▷ η.app y) ≫ (F.map f' ◁ m.as.app y)

private def evalMapComp {C D : Type} [Bicategory.{0, 0} C] [Bicategory.{0, 0} D]
    {F G H : StrictlyUnitaryLaxFunctor C D} {x y z : C}
    (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (θ : G.toLaxFunctor ⟶ H.toLaxFunctor)
    (f : x ⟶ y) (g : y ⟶ z) :
    evalMap η f ≫ evalMap θ g ⟶ evalMap (η ≫ θ) (f ≫ g) :=
  (α_ _ _ _).hom ≫
    (F.map f ◁ ((α_ _ _ _).inv ≫ (η.naturality g ▷ θ.app z) ≫ (α_ _ _ _).hom)) ≫
    (α_ _ _ _).inv ≫
    (F.mapComp f g ▷ (η.app z ≫ θ.app z))

/-- The canonical evaluation normal lax functor `Fun₂ C D × C → D`. -/
noncomputable def eval (C D : Type) [Bicategory.{0, 0} C] [Bicategory.{0, 0} D]
    [Bicategory.Strict D] :
    StrictlyUnitaryLaxFunctor (Fun₂ C D × C) D :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun p => p.1.obj p.2
      map := fun f => evalMap f.1.hom f.2
      map₂ := fun α => evalMap₂ α.1.hom α.2
      map₂_id := fun {p q} f => by
        let helper : ∀ {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
            (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (f₀ : x ⟶ y),
            evalMap₂ (𝟙 η) (𝟙 f₀) = 𝟙 (evalMap η f₀) := by
          intro F G x y η f₀
          dsimp only [evalMap₂, evalMap]
          have h1 : (𝟙 η : η ⟶ η).as.app y = 𝟙 (η.app y) := rfl
          rw [h1, F.map₂_id]
          simp
        exact helper f.1.hom f.2
      map₂_comp := fun {p q f g h} α β => by
        let helper : ∀ {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
            {η₁ η₂ η₃ : F.toLaxFunctor ⟶ G.toLaxFunctor} {f₁ f₂ f₃ : x ⟶ y}
            (m₁ : η₁ ⟶ η₂) (m₂ : η₂ ⟶ η₃) (α₁ : f₁ ⟶ f₂) (α₂ : f₂ ⟶ f₃),
            evalMap₂ (m₁ ≫ m₂) (α₁ ≫ α₂) = evalMap₂ m₁ α₁ ≫ evalMap₂ m₂ α₂ := by
          intro F G x y η₁ η₂ η₃ f₁ f₂ f₃ m₁ m₂ α₁ α₂
          dsimp only [evalMap₂, evalMap]
          have h1 : (m₁ ≫ m₂).as.app y = m₁.as.app y ≫ m₂.as.app y := rfl
          rw [h1, F.map₂_comp, comp_whiskerRight, whiskerLeft_comp]
          simp only [Category.assoc]
          congr 1
          rw [← Category.assoc, ← whisker_exchange, Category.assoc]
        exact helper α.1.hom β.1.hom α.2 β.2
      map_id := fun p => by
        let helper : ∀ (F : StrictlyUnitaryLaxFunctor C D) (x : C),
            evalMap (𝟙 F.toLaxFunctor) (𝟙 x) = 𝟙 (F.obj x) := by
          intro F x
          dsimp only [evalMap]
          rw [F.map_id, Lax.LaxTrans.id_app, Bicategory.Strict.id_comp]
        exact helper p.1 p.2
      mapComp := fun f g => evalMapComp f.1.hom g.1.hom f.2 g.2
      mapComp_naturality_left := fun {p q r f f'} η g => by
        let helper : ∀ {F G H : StrictlyUnitaryLaxFunctor C D} {x y z : C}
            {η₀ η' : F.toLaxFunctor ⟶ G.toLaxFunctor} {f₀ f'₀ : x ⟶ y}
            (m : η₀ ⟶ η') (α : f₀ ⟶ f'₀) (θ : G.toLaxFunctor ⟶ H.toLaxFunctor) (g₀ : y ⟶ z),
            evalMapComp η₀ θ f₀ g₀ ≫ evalMap₂ (m ▷ θ) (α ▷ g₀) =
              evalMap₂ m α ▷ evalMap θ g₀ ≫ evalMapComp η' θ f'₀ g₀ := by
          intro F G H x y z η₀ η' f₀ f'₀ m α θ g₀
          have hmod := m.as.naturality g₀
          have hnat := F.mapComp_naturality_left α g₀
          have hbody :
              ((α_ (F.map f₀) (η₀.app y) (G.map g₀ ≫ θ.app z)).hom ≫
                  F.map f₀ ◁ ((α_ (η₀.app y) (G.map g₀) (θ.app z)).inv ≫
                    η₀.naturality g₀ ▷ θ.app z ≫
                    (α_ (F.map g₀) (η₀.app z) (θ.app z)).hom) ≫
                  (α_ (F.map f₀) (F.map g₀) (η₀.app z ≫ θ.app z)).inv ≫
                  F.mapComp f₀ g₀ ▷ (η₀.app z ≫ θ.app z)) ≫
                F.map₂ (α ▷ g₀) ▷ (η₀.app z ≫ θ.app z) ≫
                F.map (f'₀ ≫ g₀) ◁ (m.as.app z ▷ θ.app z) =
              ((F.map₂ α ▷ η₀.app y) ≫ (F.map f'₀ ◁ m.as.app y)) ▷ (G.map g₀ ≫ θ.app z) ≫
                (α_ (F.map f'₀) (η'.app y) (G.map g₀ ≫ θ.app z)).hom ≫
                F.map f'₀ ◁ ((α_ (η'.app y) (G.map g₀) (θ.app z)).inv ≫
                  η'.naturality g₀ ▷ θ.app z ≫
                  (α_ (F.map g₀) (η'.app z) (θ.app z)).hom) ≫
                (α_ (F.map f'₀) (F.map g₀) (η'.app z ≫ θ.app z)).inv ≫
                F.mapComp f'₀ g₀ ▷ (η'.app z ≫ θ.app z) := by
            calc
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η₀.naturality g₀ ▷ θ.app z) ⊗≫
                  (F.mapComp f₀ g₀ ≫ F.map₂ (α ▷ g₀)) ▷ (η₀.app z ≫ θ.app z) ⊗≫
                  F.map (f'₀ ≫ g₀) ◁ (m.as.app z ▷ θ.app z) ⊗≫ 𝟙 _ := by
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η₀.naturality g₀ ▷ θ.app z) ⊗≫
                  F.map₂ α ▷ (F.map g₀ ≫ (η₀.app z ≫ θ.app z)) ⊗≫
                  (F.mapComp f'₀ g₀ ▷ (η₀.app z ≫ θ.app z) ≫
                    F.map (f'₀ ≫ g₀) ◁ (m.as.app z ▷ θ.app z)) ⊗≫ 𝟙 _ := by
                rw [hnat]
                bicategory
              _ = 𝟙 _ ⊗≫
                  (F.map f₀ ◁ (η₀.naturality g₀ ▷ θ.app z) ⊗≫
                    F.map₂ α ▷ (F.map g₀ ≫ (η₀.app z ≫ θ.app z))) ⊗≫
                  (F.map f'₀ ≫ F.map g₀) ◁ (m.as.app z ▷ θ.app z) ⊗≫
                  F.mapComp f'₀ g₀ ▷ (η'.app z ≫ θ.app z) ⊗≫ 𝟙 _ := by
                rw [← whisker_exchange]
                bicategory
              _ = 𝟙 _ ⊗≫
                  (F.map f₀ ◁ (η₀.naturality g₀ ▷ θ.app z) ≫
                    F.map₂ α ▷ ((F.map g₀ ≫ η₀.app z) ≫ θ.app z)) ⊗≫
                  (F.map f'₀ ≫ F.map g₀) ◁ (m.as.app z ▷ θ.app z) ⊗≫
                  F.mapComp f'₀ g₀ ▷ (η'.app z ≫ θ.app z) ⊗≫ 𝟙 _ := by
                bicategory
              _ = 𝟙 _ ⊗≫
                  (F.map₂ α ▷ η₀.app y) ▷ (G.map g₀ ≫ θ.app z) ⊗≫
                  F.map f'₀ ◁ ((η₀.naturality g₀ ≫ F.map g₀ ◁ m.as.app z) ▷ θ.app z) ⊗≫
                  F.mapComp f'₀ g₀ ▷ (η'.app z ≫ θ.app z) ⊗≫ 𝟙 _ := by
                rw [whisker_exchange]
                bicategory
              _ = _ := by
                rw [← hmod]
                bicategory
          dsimp only [evalMap₂, evalMapComp, evalMap]
          exact hbody
        exact helper η.1.hom η.2 g.1.hom g.2
      mapComp_naturality_right := fun {p q r} f {g g'} β => by
        let helper : ∀ {F G H : StrictlyUnitaryLaxFunctor C D} {x y z : C}
            (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (f₀ : x ⟶ y)
            {θ θ' : G.toLaxFunctor ⟶ H.toLaxFunctor} {g₀ g'₀ : y ⟶ z}
            (n : θ ⟶ θ') (β₀ : g₀ ⟶ g'₀),
            evalMapComp η θ f₀ g₀ ≫ evalMap₂ (η ◁ n) (f₀ ◁ β₀) =
              evalMap η f₀ ◁ evalMap₂ n β₀ ≫ evalMapComp η θ' f₀ g'₀ := by
          intro F G H x y z η f₀ θ θ' g₀ g'₀ n β₀
          have hnat := F.mapComp_naturality_right f₀ β₀
          have hfn := η.naturality_naturality β₀
          have hbody :
              ((α_ (F.map f₀) (η.app y) (G.map g₀ ≫ θ.app z)).hom ≫
                  F.map f₀ ◁ ((α_ (η.app y) (G.map g₀) (θ.app z)).inv ≫
                    η.naturality g₀ ▷ θ.app z ≫
                    (α_ (F.map g₀) (η.app z) (θ.app z)).hom) ≫
                  (α_ (F.map f₀) (F.map g₀) (η.app z ≫ θ.app z)).inv ≫
                  F.mapComp f₀ g₀ ▷ (η.app z ≫ θ.app z)) ≫
                F.map₂ (f₀ ◁ β₀) ▷ (η.app z ≫ θ.app z) ≫
                F.map (f₀ ≫ g'₀) ◁ (η.app z ◁ n.as.app z) =
              (F.map f₀ ≫ η.app y) ◁ (G.map₂ β₀ ▷ θ.app z ≫ G.map g'₀ ◁ n.as.app z) ≫
                (α_ (F.map f₀) (η.app y) (G.map g'₀ ≫ θ'.app z)).hom ≫
                F.map f₀ ◁ ((α_ (η.app y) (G.map g'₀) (θ'.app z)).inv ≫
                  η.naturality g'₀ ▷ θ'.app z ≫
                  (α_ (F.map g'₀) (η.app z) (θ'.app z)).hom) ≫
                (α_ (F.map f₀) (F.map g'₀) (η.app z ≫ θ'.app z)).inv ≫
                F.mapComp f₀ g'₀ ▷ (η.app z ≫ θ'.app z) := by
            calc
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.naturality g₀ ▷ θ.app z) ⊗≫
                  (F.mapComp f₀ g₀ ≫ F.map₂ (f₀ ◁ β₀)) ▷ (η.app z ≫ θ.app z) ⊗≫
                  F.map (f₀ ≫ g'₀) ◁ (η.app z ◁ n.as.app z) ⊗≫ 𝟙 _ := by
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.naturality g₀ ▷ θ.app z) ⊗≫
                  F.map f₀ ◁ (F.map₂ β₀ ▷ (η.app z ≫ θ.app z)) ⊗≫
                  (F.mapComp f₀ g'₀ ▷ (η.app z ≫ θ.app z) ≫
                    F.map (f₀ ≫ g'₀) ◁ (η.app z ◁ n.as.app z)) ⊗≫ 𝟙 _ := by
                rw [hnat]
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ ((η.naturality g₀ ≫ F.map₂ β₀ ▷ η.app z) ▷ θ.app z) ⊗≫
                  F.map f₀ ◁ ((F.map g'₀ ≫ η.app z) ◁ n.as.app z) ⊗≫
                  F.mapComp f₀ g'₀ ▷ (η.app z ≫ θ'.app z) ⊗≫ 𝟙 _ := by
                rw [← whisker_exchange]
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.app y ◁ G.map₂ β₀ ▷ θ.app z) ⊗≫
                  F.map f₀ ◁ (η.naturality g'₀ ▷ θ.app z ≫
                    (F.map g'₀ ≫ η.app z) ◁ n.as.app z) ⊗≫
                  F.mapComp f₀ g'₀ ▷ (η.app z ≫ θ'.app z) ⊗≫ 𝟙 _ := by
                rw [hfn]
                bicategory
              _ = _ := by
                rw [← whisker_exchange]
                bicategory
          dsimp only [evalMap₂, evalMapComp, evalMap]
          exact hbody
        exact helper f.1.hom f.2 β.1.hom β.2
      map₂_associator := fun {p q r s} f g h => by
        let helper : ∀ {F G H K : StrictlyUnitaryLaxFunctor C D} {x y z w : C}
            (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (θ : G.toLaxFunctor ⟶ H.toLaxFunctor)
            (κ : H.toLaxFunctor ⟶ K.toLaxFunctor) (f₀ : x ⟶ y) (g₀ : y ⟶ z) (h₀ : z ⟶ w),
            (evalMapComp η θ f₀ g₀ ▷ evalMap κ h₀) ≫
                evalMapComp (η ≫ θ) κ (f₀ ≫ g₀) h₀ ≫
                evalMap₂ (α_ η θ κ).hom (α_ f₀ g₀ h₀).hom =
              (α_ (evalMap η f₀) (evalMap θ g₀) (evalMap κ h₀)).hom ≫
                (evalMap η f₀ ◁ evalMapComp θ κ g₀ h₀) ≫
                evalMapComp η (θ ≫ κ) f₀ (g₀ ≫ h₀) := by
          intro F G H K x y z w η θ κ f₀ g₀ h₀
          have ha : (α_ η θ κ).hom.as.app w = (α_ (η.app w) (θ.app w) (κ.app w)).hom := rfl
          have hcn : (η ≫ θ).naturality h₀ =
              (α_ (η.app z) (θ.app z) (H.map h₀)).hom ≫
                η.app z ◁ θ.naturality h₀ ≫
                  (α_ (η.app z) (G.map h₀) (θ.app w)).inv ≫
                    η.naturality h₀ ▷ θ.app w ≫
                    (α_ (F.map h₀) (η.app w) (θ.app w)).hom :=
            Lax.LaxTrans.comp_naturality η θ h₀
          have hbody :
              (((α_ (F.map f₀) (η.app y) (G.map g₀ ≫ θ.app z)).hom ≫
                  F.map f₀ ◁ ((α_ (η.app y) (G.map g₀) (θ.app z)).inv ≫
                    η.naturality g₀ ▷ θ.app z ≫
                    (α_ (F.map g₀) (η.app z) (θ.app z)).hom) ≫
                  (α_ (F.map f₀) (F.map g₀) (η.app z ≫ θ.app z)).inv ≫
                  F.mapComp f₀ g₀ ▷ (η.app z ≫ θ.app z)) ▷ (H.map h₀ ≫ κ.app w)) ≫
                ((α_ (F.map (f₀ ≫ g₀)) (η.app z ≫ θ.app z) (H.map h₀ ≫ κ.app w)).hom ≫
                  F.map (f₀ ≫ g₀) ◁ ((α_ (η.app z ≫ θ.app z) (H.map h₀) (κ.app w)).inv ≫
                    ((α_ (η.app z) (θ.app z) (H.map h₀)).hom ≫
                      η.app z ◁ θ.naturality h₀ ≫
                      (α_ (η.app z) (G.map h₀) (θ.app w)).inv ≫
                      η.naturality h₀ ▷ θ.app w ≫
                      (α_ (F.map h₀) (η.app w) (θ.app w)).hom) ▷ κ.app w ≫
                    (α_ (F.map h₀) (η.app w ≫ θ.app w) (κ.app w)).hom) ≫
                  (α_ (F.map (f₀ ≫ g₀)) (F.map h₀) ((η.app w ≫ θ.app w) ≫ κ.app w)).inv ≫
                  F.mapComp (f₀ ≫ g₀) h₀ ▷ ((η.app w ≫ θ.app w) ≫ κ.app w)) ≫
                F.map₂ (α_ f₀ g₀ h₀).hom ▷ ((η.app w ≫ θ.app w) ≫ κ.app w) ≫
                F.map (f₀ ≫ g₀ ≫ h₀) ◁ (α_ (η.app w) (θ.app w) (κ.app w)).hom =
              (α_ (F.map f₀ ≫ η.app y) (G.map g₀ ≫ θ.app z) (H.map h₀ ≫ κ.app w)).hom ≫
                ((F.map f₀ ≫ η.app y) ◁ ((α_ (G.map g₀) (θ.app z) (H.map h₀ ≫ κ.app w)).hom ≫
                  G.map g₀ ◁ ((α_ (θ.app z) (H.map h₀) (κ.app w)).inv ≫
                    θ.naturality h₀ ▷ κ.app w ≫
                    (α_ (G.map h₀) (θ.app w) (κ.app w)).hom) ≫
                  (α_ (G.map g₀) (G.map h₀) (θ.app w ≫ κ.app w)).inv ≫
                  G.mapComp g₀ h₀ ▷ (θ.app w ≫ κ.app w))) ≫
                ((α_ (F.map f₀) (η.app y) (G.map (g₀ ≫ h₀) ≫ (θ.app w ≫ κ.app w))).hom ≫
                  F.map f₀ ◁ ((α_ (η.app y) (G.map (g₀ ≫ h₀)) (θ.app w ≫ κ.app w)).inv ≫
                    η.naturality (g₀ ≫ h₀) ▷ (θ.app w ≫ κ.app w) ≫
                    (α_ (F.map (g₀ ≫ h₀)) (η.app w) (θ.app w ≫ κ.app w)).hom) ≫
                  (α_ (F.map f₀) (F.map (g₀ ≫ h₀)) (η.app w ≫ (θ.app w ≫ κ.app w))).inv ≫
                  F.mapComp f₀ (g₀ ≫ h₀) ▷ (η.app w ≫ (θ.app w ≫ κ.app w))) := by
            let tail : (η.app z ≫ θ.app z) ≫ H.map h₀ ≫ κ.app w ⟶
                F.map h₀ ≫ (η.app w ≫ θ.app w) ≫ κ.app w :=
              (α_ (η.app z ≫ θ.app z) (H.map h₀) (κ.app w)).inv ≫
                ((α_ (η.app z) (θ.app z) (H.map h₀)).hom ≫
                  η.app z ◁ θ.naturality h₀ ≫
                  (α_ (η.app z) (G.map h₀) (θ.app w)).inv ≫
                  η.naturality h₀ ▷ θ.app w ≫
                  (α_ (F.map h₀) (η.app w) (θ.app w)).hom) ▷ κ.app w ≫
                (α_ (F.map h₀) (η.app w ≫ θ.app w) (κ.app w)).hom
            calc
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.naturality g₀ ▷ (θ.app z ≫ H.map h₀ ≫ κ.app w)) ⊗≫
                  (F.mapComp f₀ g₀ ▷ ((η.app z ≫ θ.app z) ≫ H.map h₀ ≫ κ.app w) ≫
                    F.map (f₀ ≫ g₀) ◁ tail) ⊗≫
                  F.mapComp (f₀ ≫ g₀) h₀ ▷ ((η.app w ≫ θ.app w) ≫ κ.app w) ⊗≫
                  F.map₂ (α_ f₀ g₀ h₀).hom ▷ ((η.app w ≫ θ.app w) ≫ κ.app w) ⊗≫ 𝟙 _ := by
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.naturality g₀ ▷ (θ.app z ≫ H.map h₀ ≫ κ.app w)) ⊗≫
                  (F.map f₀ ≫ F.map g₀) ◁ tail ⊗≫
                  (F.mapComp f₀ g₀ ▷ F.map h₀ ≫ F.mapComp (f₀ ≫ g₀) h₀ ≫
                    F.map₂ (α_ f₀ g₀ h₀).hom) ▷ (η.app w ≫ θ.app w ≫ κ.app w) ⊗≫ 𝟙 _ := by
                rw [← whisker_exchange]
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ (η.naturality g₀ ▷ (θ.app z ≫ H.map h₀ ≫ κ.app w)) ⊗≫
                  (F.map f₀ ≫ F.map g₀) ◁ (𝟙 ((η.app z ≫ θ.app z) ≫ H.map h₀ ≫ κ.app w) ⊗≫
                    η.app z ◁ (θ.naturality h₀ ▷ κ.app w) ⊗≫
                    η.naturality h₀ ▷ (θ.app w ≫ κ.app w) ⊗≫
                    𝟙 (F.map h₀ ≫ (η.app w ≫ θ.app w) ≫ κ.app w)) ⊗≫
                  (F.mapComp f₀ g₀ ▷ F.map h₀ ≫ F.mapComp (f₀ ≫ g₀) h₀ ≫
                    F.map₂ (α_ f₀ g₀ h₀).hom) ▷ (η.app w ≫ θ.app w ≫ κ.app w) ⊗≫ 𝟙 _ := by
                dsimp only [tail]
                bicategory
              _ = 𝟙 _ ⊗≫
                  F.map f₀ ◁ ((η.naturality g₀ ▷ (θ.app z ≫ H.map h₀) ≫
                    (F.map g₀ ≫ η.app z) ◁ θ.naturality h₀) ▷ κ.app w) ⊗≫
                  F.map f₀ ◁ F.map g₀ ◁ (η.naturality h₀ ▷ (θ.app w ≫ κ.app w)) ⊗≫
                  F.map f₀ ◁ (F.mapComp g₀ h₀ ▷ (η.app w ≫ θ.app w ≫ κ.app w)) ⊗≫
                  F.mapComp f₀ (g₀ ≫ h₀) ▷ (η.app w ≫ θ.app w ≫ κ.app w) ⊗≫ 𝟙 _ := by
                rw [F.map₂_associator]
                bicategory
              _ = 𝟙 _ ⊗≫
                  (F.map f₀ ≫ η.app y) ◁ G.map g₀ ◁ (θ.naturality h₀ ▷ κ.app w) ⊗≫
                  F.map f₀ ◁ (((α_ (η.app y) (G.map g₀) (G.map h₀)).inv ≫
                    η.naturality g₀ ▷ G.map h₀ ≫ (α_ (F.map g₀) (η.app z) (G.map h₀)).hom ≫
                    F.map g₀ ◁ η.naturality h₀ ≫ (α_ (F.map g₀) (F.map h₀) (η.app w)).inv ≫
                    F.mapComp g₀ h₀ ▷ η.app w) ▷ (θ.app w ≫ κ.app w)) ⊗≫
                  F.mapComp f₀ (g₀ ≫ h₀) ▷ (η.app w ≫ θ.app w ≫ κ.app w) ⊗≫ 𝟙 _ := by
                rw [← whisker_exchange]
                bicategory
              _ = _ := by
                rw [← η.naturality_comp g₀ h₀]
                bicategory
          dsimp only [evalMap₂, evalMapComp, evalMap]
          rw [ha, hcn]
          exact hbody
        exact helper f.1.hom g.1.hom h.1.hom f.2 g.2 h.2
      map₂_leftUnitor := fun {p q} f => by
        let helper : ∀ {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
            (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (f₀ : x ⟶ y),
            evalMap₂ ((λ_ η).inv) ((λ_ f₀).inv) =
              (λ_ (evalMap η f₀)).inv ≫
                eqToHom (by simp only [evalMap, F.map_id, Lax.LaxTrans.id_app]; simp) ≫
                evalMapComp (𝟙 F.toLaxFunctor) η (𝟙 x) f₀ := by
          intro F G x y η f₀
          have hmapid : evalMap (𝟙 F.toLaxFunctor) (𝟙 x) = 𝟙 (F.obj x) := by
            dsimp only [evalMap]
            rw [F.map_id, Lax.LaxTrans.id_app, Bicategory.Strict.id_comp]
          have hidapp : (𝟙 F.toLaxFunctor : F.toLaxFunctor ⟶ F.toLaxFunctor).app x =
              𝟙 (F.obj x) := rfl
          have h1 : (λ_ (evalMap η f₀)).inv ≫ eqToHom (by rw [hmapid] :
                𝟙 (F.obj x) ≫ evalMap η f₀ =
                  evalMap (𝟙 F.toLaxFunctor) (𝟙 x) ≫ evalMap η f₀) =
              eqToHom (by simp [evalMap, hidapp, F.map_id]) := by
            simp [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv, eqToHom_trans]
          rw [← Category.assoc (λ_ (evalMap η f₀)).inv, h1]
          have hidnat : (𝟙 F.toLaxFunctor : F.toLaxFunctor ⟶ F.toLaxFunctor).naturality f₀ =
              (λ_ (F.map f₀)).hom ≫ (ρ_ (F.map f₀)).inv :=
            Lax.LaxTrans.id_naturality F.toLaxFunctor f₀
          have hbody : (F.map₂ (λ_ f₀).inv ▷ η.app y) ≫
              (F.map (𝟙 x ≫ f₀) ◁ (λ_ (η.app y)).inv) =
              eqToHom (show F.map f₀ ≫ η.app y =
                  (F.map (𝟙 x) ≫ 𝟙 (F.obj x)) ≫ F.map f₀ ≫ η.app y by
                rw [F.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.id_comp]) ≫
              (α_ (F.map (𝟙 x)) (𝟙 (F.obj x)) (F.map f₀ ≫ η.app y)).hom ≫
              (F.map (𝟙 x) ◁ ((α_ (𝟙 (F.obj x)) (F.map f₀) (η.app y)).inv ≫
                (((λ_ (F.map f₀)).hom ≫ (ρ_ (F.map f₀)).inv) ▷ η.app y) ≫
                (α_ (F.map f₀) (𝟙 (F.obj y)) (η.app y)).hom)) ≫
              (α_ (F.map (𝟙 x)) (F.map f₀) (𝟙 (F.obj y) ≫ η.app y)).inv ≫
              (F.mapComp (𝟙 x) f₀ ▷ (𝟙 (F.obj y) ≫ η.app y)) := by
            rw [F.map₂_leftUnitor, F.mapId_eq_eqToHom]
            simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
              Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
              whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc]
            have hex : (F.mapComp (𝟙 x) f₀ ▷ η.app y) ≫
                eqToHom (congrArg (F.map (𝟙 x ≫ f₀) ≫ ·)
                  (Bicategory.Strict.id_comp (η.app y)).symm) =
                eqToHom (congrArg ((F.map (𝟙 x) ≫ F.map f₀) ≫ ·)
                  (Bicategory.Strict.id_comp (η.app y)).symm) ≫
                  (F.mapComp (𝟙 x) f₀ ▷ (𝟙 (F.obj y) ≫ η.app y)) := by
              have h2 := (whisker_exchange (F.mapComp (𝟙 x) f₀)
                (eqToHom (Bicategory.Strict.id_comp (η.app y)).symm)).symm
              simpa only [whiskerLeft_eqToHom] using h2
            rw [hex]
            simp only [← Category.assoc, eqToHom_trans]
          dsimp only [evalMap₂, evalMapComp, evalMap]
          rw [hidnat]
          exact hbody
        exact helper f.1.hom f.2
      map₂_rightUnitor := fun {p q} f => by
        let helper : ∀ {F G : StrictlyUnitaryLaxFunctor C D} {x y : C}
            (η : F.toLaxFunctor ⟶ G.toLaxFunctor) (f₀ : x ⟶ y),
            evalMap₂ ((ρ_ η).inv) ((ρ_ f₀).inv) =
              (ρ_ (evalMap η f₀)).inv ≫
                eqToHom (by dsimp only [evalMap]; rw [G.map_id, Lax.LaxTrans.id_app,
                  Bicategory.Strict.id_comp]) ≫
                evalMapComp η (𝟙 G.toLaxFunctor) f₀ (𝟙 y) := by
          intro F G x y η f₀
          have hmapid : evalMap (𝟙 G.toLaxFunctor) (𝟙 y) = 𝟙 (G.obj y) := by
            dsimp only [evalMap]
            rw [G.map_id, Lax.LaxTrans.id_app, Bicategory.Strict.id_comp]
          have hidapp : (𝟙 G.toLaxFunctor : G.toLaxFunctor ⟶ G.toLaxFunctor).app y =
              𝟙 (G.obj y) := rfl
          have h1 : (ρ_ (evalMap η f₀)).inv ≫ eqToHom (by rw [hmapid] :
                evalMap η f₀ ≫ 𝟙 (G.obj y) =
                  evalMap η f₀ ≫ evalMap (𝟙 G.toLaxFunctor) (𝟙 y)) =
              eqToHom (by simp only [evalMap, hidapp, G.map_id, Bicategory.Strict.comp_id]) := by
            simp [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, eqToHom_trans]
          rw [← Category.assoc (ρ_ (evalMap η f₀)).inv, h1]
          have hnatid := η.naturality_id y
          have hnatid' : η.naturality (𝟙 y) =
              (η.app y ◁ eqToHom (G.map_id y)) ≫
                (ρ_ (η.app y)).hom ≫ (λ_ (η.app y)).inv ≫
                (eqToHom (F.map_id y).symm ▷ η.app y) := by
            rw [← F.mapId_eq_eqToHom]
            calc
              η.naturality (𝟙 y) = (η.app y ◁ eqToHom (G.map_id y)) ≫
                  (η.app y ◁ eqToHom (G.map_id y).symm) ≫ η.naturality (𝟙 y) := by
                simp [whiskerLeft_eqToHom]
              _ = (η.app y ◁ eqToHom (G.map_id y)) ≫
                  (η.app y ◁ G.mapId y ≫ η.naturality (𝟙 y)) := by
                rw [← G.mapId_eq_eqToHom]
              _ = _ := by
                rw [hnatid]
          have hbody : (F.map₂ (ρ_ f₀).inv ▷ η.app y) ≫
              (F.map (f₀ ≫ 𝟙 y) ◁ (ρ_ (η.app y)).inv) =
              eqToHom (show F.map f₀ ≫ η.app y =
                  (F.map f₀ ≫ η.app y) ≫ G.map (𝟙 y) ≫ 𝟙 (G.obj y) by
                rw [G.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]) ≫
              (α_ (F.map f₀) (η.app y) (G.map (𝟙 y) ≫ 𝟙 (G.obj y))).hom ≫
              (F.map f₀ ◁ ((α_ (η.app y) (G.map (𝟙 y)) (𝟙 (G.obj y))).inv ≫
                (η.naturality (𝟙 y) ▷ 𝟙 (G.obj y)) ≫
                (α_ (F.map (𝟙 y)) (η.app y) (𝟙 (G.obj y))).hom)) ≫
              (α_ (F.map f₀) (F.map (𝟙 y)) (η.app y ≫ 𝟙 (G.obj y))).inv ≫
              (F.mapComp f₀ (𝟙 y) ▷ (η.app y ≫ 𝟙 (G.obj y))) := by
            rw [hnatid', F.map₂_rightUnitor, F.mapId_eq_eqToHom]
            simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
              Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
              whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc]
            have hex : (F.mapComp f₀ (𝟙 y) ▷ η.app y) ≫
                eqToHom (congrArg (F.map (f₀ ≫ 𝟙 y) ≫ ·)
                  (Bicategory.Strict.comp_id (η.app y)).symm) =
                eqToHom (congrArg ((F.map f₀ ≫ F.map (𝟙 y)) ≫ ·)
                  (Bicategory.Strict.comp_id (η.app y)).symm) ≫
                  (F.mapComp f₀ (𝟙 y) ▷ (η.app y ≫ 𝟙 (G.obj y))) := by
              have h2 := (whisker_exchange (F.mapComp f₀ (𝟙 y))
                (eqToHom (Bicategory.Strict.comp_id (η.app y)).symm)).symm
              simpa only [whiskerLeft_eqToHom] using h2
            rw [hex]
            simp only [← Category.assoc, eqToHom_trans]
          dsimp only [evalMap₂, evalMapComp, evalMap]
          exact hbody
        exact helper f.1.hom f.2 }

end Eval

/-- Product of a normal lax functor `Φ : B → D` with the identity on `C`. -/
noncomputable def prodWithId {B C D : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} C]
    [Bicategory.{0, 0} D] (Φ : StrictlyUnitaryLaxFunctor B D) :
    StrictlyUnitaryLaxFunctor (B × C) (D × C) :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun p => (Φ.obj p.1, p.2)
      map := fun f => (Φ.map f.1, f.2)
      map₂ := fun α => (Φ.map₂ α.1, α.2)
      map₂_id := fun f => Prod.ext (Φ.map₂_id f.1) rfl
      map₂_comp := fun α β => Prod.ext (Φ.map₂_comp α.1 β.1) rfl
      map_id := fun p => Prod.ext (Φ.map_id p.1) rfl
      mapComp := fun f g => (Φ.mapComp f.1 g.1, 𝟙 (f.2 ≫ g.2))
      mapComp_naturality_left := fun η g =>
        Prod.ext (Φ.mapComp_naturality_left η.1 g.1) (by simp)
      mapComp_naturality_right := fun {p q r} f {g g'} β =>
        Prod.ext (Φ.mapComp_naturality_right f.1 β.1) (by simp)
      map₂_associator := fun f g h =>
        Prod.ext (Φ.map₂_associator f.1 g.1 h.1) (by simp)
      map₂_leftUnitor := fun f => by
        have h := Φ.map₂_leftUnitor f.1
        rw [Φ.mapId_eq_eqToHom] at h
        refine Prod.ext ?_ (by simp)
        simpa [eqToHom_whiskerRight] using h
      map₂_rightUnitor := fun f => by
        have h := Φ.map₂_rightUnitor f.1
        rw [Φ.mapId_eq_eqToHom] at h
        refine Prod.ext ?_ (by simp)
        simpa [whiskerLeft_eqToHom] using h }

/-- A normal lax functor is a biequivalence when it is essentially surjective on objects
and locally an equivalence on hom-categories. -/
def IsBiequivalence {X Y : Type} [Bicategory.{0, 0} X] [Bicategory.{0, 0} Y]
    (Ψ : StrictlyUnitaryLaxFunctor X Y) : Prop :=
  (∀ y : Y, ∃ x : X, Nonempty (Ψ.obj x ≌ y)) ∧
    (∀ x₁ x₂ : X, (Ψ.toPrelaxFunctor.mapFunctor x₁ x₂).IsEquivalence)

/-- Does the canonical evaluation functor `Fun₂ C D × C → D` induce a biequivalence
`Fun₂ B (Fun₂ C D) ≃ Fun₂ (B × C) D` for all 2-categories `B, C, D`? -/
theorem main :
    ∀ (B C D : Type) [Bicategory.{0, 0} B] [Bicategory.{0, 0} C] [Bicategory.{0, 0} D]
      [Bicategory.Strict B] [Bicategory.Strict C] [Bicategory.Strict D],
      ∃ Ψ : StrictlyUnitaryLaxFunctor (Fun₂ B (Fun₂ C D)) (Fun₂ (B × C) D),
        (∀ Φ : Fun₂ B (Fun₂ C D), Ψ.obj Φ = (prodWithId (C := C) Φ).comp (eval C D)) ∧
          IsBiequivalence Ψ := by
  sorry

end OMA.S_mo_444518
