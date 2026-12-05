import OMAStatements.S_mo_413724
import Mathlib

namespace OMA.P_mo_413724

open CategoryTheory Bicategory
open scoped Lax.LaxTrans
open OMA.S_mo_413724

universe u

private theorem point_eq (a : TerminalTwo) : a = point := by
  rcases a with ⟨⟨⟨⟩⟩⟩
  rfl

private theorem arrow_eq (g : point ⟶ point) : g = 𝟙 point := by
  rcases g with ⟨⟨⟨h⟩⟩⟩
  rfl

private theorem unit_mul (M : Monads.{u}) (x : M.obj point) :
    (M.mapId point).toNatTrans.app ((M.map (𝟙 point)).toFunctor.obj x) ≫
      (M.mapComp (𝟙 point) (𝟙 point)).toNatTrans.app x = 𝟙 _ := by
  have h := M.map₂_rightUnitor (𝟙 point)
  have he : (ρ_ (𝟙 point : point ⟶ point)).inv = 𝟙 (𝟙 point) := Subsingleton.elim _ _
  rw [he, PrelaxFunctor.map₂_id] at h
  have hx := congrArg (fun η => η.toNatTrans.app x) h
  dsimp [Cat.bicategory, Cat.Hom.instCategory, Functor.rightUnitor, NatTrans.toCatHom₂] at hx
  simpa using hx.symm

private def liftApp {M : Monads.{u}} {X : Cat.{u,u}}
    (f : M.obj point ⟶ X) (a : TerminalTwo) : M.obj a ⟶ X :=
  (point_eq a).symm ▸ f

private def lift {M : Monads.{u}} {X : Cat.{u,u}}
    (f : M.obj point ⟶ X) : M ⟶ trivial X where
  app := liftApp f
  naturality {a b} g := by
    have ha := point_eq a
    have hb := point_eq b
    subst a
    subst b
    have hg := arrow_eq g
    subst g
    exact (ρ_ f).hom ≫ (λ_ f).inv ≫ M.mapId point ▷ f
  naturality_naturality {a b} {g h} α := by
    have ha := point_eq a
    have hb := point_eq b
    subst a
    subst b
    have hg := arrow_eq g
    have hh := arrow_eq h
    subst g
    subst h
    have hα : α = 𝟙 _ := Subsingleton.elim _ _
    subst α
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    dsimp [liftApp, OMA.S_mo_413724.trivial, asLax, Monad.id, Cat.bicategory,
      Cat.Hom.instCategory, Functor.associator, Functor.leftUnitor, Functor.rightUnitor,
      NatTrans.toCatHom₂]
    simp
  naturality_id a := by
    have ha := point_eq a
    subst a
    apply Cat.Hom₂.ext
    ext x
    change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ f.toFunctor.map ((M.mapId point).toNatTrans.app x)) =
      𝟙 _ ≫ 𝟙 _ ≫ f.toFunctor.map ((M.mapId point).toNatTrans.app x)
    simp
  naturality_comp {a b c} g h := by
    have ha := point_eq a
    have hb := point_eq b
    have hc := point_eq c
    subst a
    subst b
    subst c
    have hg := arrow_eq g
    have hh := arrow_eq h
    subst g
    subst h
    apply Cat.Hom₂.ext
    ext x
    dsimp [liftApp, OMA.S_mo_413724.trivial, asLax, Monad.id, Cat.bicategory,
      Cat.Hom.instCategory, Functor.associator, Functor.leftUnitor, Functor.rightUnitor,
      NatTrans.toCatHom₂]
    simp only [Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp, unit_mul]
    simp

private theorem lift_app {M : Monads.{u}} {X : Cat.{u,u}} (f : M.obj point ⟶ X) :
    (lift f).app point = f := rfl

private theorem naturality_to_trivial {M : Monads.{u}} {X : Cat.{u,u}}
    (f : M ⟶ trivial X) :
    f.naturality (𝟙 point) = (ρ_ (f.app point)).hom ≫ (λ_ (f.app point)).inv ≫
      M.mapId point ▷ f.app point := by
  have h := f.naturality_id point
  change (f.app point ◁ 𝟙 (𝟙 X)) ≫ f.naturality (𝟙 point) = _ at h
  erw [Bicategory.whiskerLeft_id, Category.id_comp] at h
  exact h

private theorem laxExt {M N : Monads.{u}} {f g : Lax.LaxTrans M N}
    (happ : f.app = g.app)
    (hnat : ∀ {a b : TerminalTwo} (j : a ⟶ b), HEq (f.naturality j) (g.naturality j)) :
    f = g := by
  cases f
  cases g
  dsimp at happ hnat
  cases happ
  congr
  funext a b j
  exact eq_of_heq (hnat j)

private theorem lift_unique {M : Monads.{u}} {X : Cat.{u,u}} (f : M ⟶ trivial X) :
    lift (f.app point) = f := by
  apply laxExt
  · funext a
    have ha := point_eq a
    subst a
    rfl
  · intro a b g
    have ha := point_eq a
    have hb := point_eq b
    subst a
    subst b
    have hg := arrow_eq g
    subst g
    exact heq_of_eq (naturality_to_trivial f).symm

private def liftMod {M : Monads.{u}} {X : Cat.{u,u}} {f g : M ⟶ trivial X}
    (α : f.app point ⟶ g.app point) : f ⟶ g where
  as :=
    { app := fun a => (point_eq a).symm ▸ α
      naturality := by
        intro a b j
        have ha := point_eq a
        have hb := point_eq b
        subst a
        subst b
        have hj := arrow_eq j
        subst j
        rw [naturality_to_trivial f, naturality_to_trivial g]
        apply Cat.Hom₂.ext
        ext x
        change α.toNatTrans.app x ≫ (𝟙 _ ≫ 𝟙 _ ≫
            (g.app point).toFunctor.map ((M.mapId point).toNatTrans.app x)) =
          (𝟙 _ ≫ 𝟙 _ ≫ (f.app point).toFunctor.map ((M.mapId point).toNatTrans.app x)) ≫
            α.toNatTrans.app ((M.map (𝟙 point)).toFunctor.obj x)
        simpa using (α.toNatTrans.naturality ((M.mapId point).toNatTrans.app x)).symm }

private theorem rightUniversal (M : Monads.{u}) (X : Cat.{u,u}) :
    HomIso (forgetHom M (trivial X)) := by
  have hsurj : Function.Surjective (forgetHom M (trivial X)).obj :=
    fun f => ⟨lift f, lift_app f⟩
  refine ⟨⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩, ?_, hsurj⟩
  · intro f g α β h
    apply Lax.LaxTrans.homCategory.ext
    intro a
    have ha := point_eq a
    subst a
    exact h
  · intro f g α
    exact ⟨liftMod α, rfl⟩
  · intro f
    obtain ⟨g, hg⟩ := hsurj f
    exact ⟨g, ⟨eqToIso hg⟩⟩
  · intro f g h
    exact (lift_unique f).symm.trans ((congrArg lift h).trans (lift_unique g))

private def endTop : Monad (ULift.{u} Bool) where
  toFunctor := (Functor.const _).obj (ULift.up true)
  η := { app x := homOfLE (by rcases x with ⟨_ | _⟩ <;> decide) }
  μ := 𝟙 _

private theorem noLeft :
    ¬ (∀ X : Cat.{u,u}, ∃ (M : Monads.{u}) (i : X ⟶ M.obj point),
      ∀ N : Monads.{u}, HomIso (forgetHom M N ⋙ Bicategory.precomp (N.obj point) i)) := by
  intro h
  let X := Cat.of (Discrete (PUnit : Type u))
  let Y := Cat.of (ULift.{u} Bool)
  let N := asLax Y endTop
  obtain ⟨M, i, hi⟩ := h X
  let k : M.obj point ⟶ Y := ((Functor.const _).obj (ULift.up false)).toCatHom
  obtain ⟨f, hf⟩ := (hi N).2.2 (i ≫ k)
  have hfg : lift (f.app point) = lift k := (hi (trivial Y)).2.1 (by
    change i ≫ (lift (f.app point)).app point = i ≫ (lift k).app point
    rw [lift_app, lift_app]
    exact hf)
  have hk : f.app point = k := by
    have hh := congrArg (fun g : M ⟶ trivial Y => g.app point) hfg
    rw [lift_app, lift_app] at hh
    exact hh
  let x : M.obj point := i.toFunctor.obj ⟨PUnit.unit⟩
  have bad : (ULift.up true : ULift.{u} Bool) ⟶ ULift.up false := by
    have hh := (f.naturality (𝟙 point)).toNatTrans.app x
    change (ULift.up true : ULift.{u} Bool) ⟶
      (f.app point).toFunctor.obj ((M.map (𝟙 point)).toFunctor.obj x) at hh
    rw [hk] at hh
    exact hh
  exact (by decide : ¬ ((ULift.up true : ULift.{u} Bool) ≤ ULift.up false)) (leOfHom bad)

end OMA.P_mo_413724

theorem OMA.solution : type_of% @OMA.S_mo_413724.main :=
  ⟨OMA.P_mo_413724.rightUniversal, OMA.P_mo_413724.noLeft⟩
