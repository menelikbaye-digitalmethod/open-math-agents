import OMAStatements.S_mo_308007
import Mathlib
open CategoryTheory Simplicial OMA.S_mo_308007
private def H : Groupoid.{0} Bool where
  Hom := fun _ _ => PUnit
  id := fun _ => ⟨⟩
  comp := fun _ _ => ⟨⟩
  inv := fun _ => ⟨⟩
private def G : Groupoid.{0} Bool where
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  inv := fun f => ⟨f.down.symm⟩
private def v (a : Bool) : V (N Bool G) := (@nerveEquiv Bool G.toCategory).symm a
private theorem conn (a b : V (N Bool H)) : Relation.EqvGen (EdgeRel _) a b := by
  letI : Category Bool := H.toCategory
  apply Relation.EqvGen.rel
  refine ⟨@ComposableArrows.mk₁ Bool H.toCategory (a.obj 0) (b.obj 0) PUnit.unit, ?_, ?_⟩ <;> apply @ComposableArrows.ext₀ Bool H.toCategory <;> rfl
private theorem same {a b : V (N Bool G)} (e : Relation.EqvGen (EdgeRel _) a b) : (@nerveEquiv Bool G.toCategory) a = (@nerveEquiv Bool G.toCategory) b := by
  letI : Category Bool := G.toCategory
  induction e with
  | rel a b h => obtain ⟨s, rfl, rfl⟩ := h; exact (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).down
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k
private theorem mapped {X Y : SSet} (f : X ⟶ Y) {a b : V X} (h : Relation.EqvGen (EdgeRel X) a b) : Relation.EqvGen (EdgeRel Y) (f.app _ a) (f.app _ b) := by
  induction h with
  | rel a b h =>
    obtain ⟨e,rfl,rfl⟩ := h
    apply Relation.EqvGen.rel
    refine ⟨f.app _ e, ?_, ?_⟩ <;> exact (ConcreteCategory.congr_hom (f.naturality _) e).symm
  | refl => apply Relation.EqvGen.refl
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ h k => exact Relation.EqvGen.trans _ _ _ h k

theorem OMA.solution : type_of% @OMA.S_mo_308007.main := by
  refine ⟨Bool, inferInstance, H, G, ?_, ?_, ?_⟩
  · intro a
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun x => @Iso.ext Bool H.toCategory _ _ _ _ rfl, right_inv := fun x => @Iso.ext Bool G.toCategory _ _ _ _ rfl, map_mul' := fun _ _ => by simp }⟩
  · intro f hf
    obtain ⟨a,ha⟩ := hf.2 (v false)
    obtain ⟨b,hb⟩ := hf.2 (v true)
    have eq := (same ha).symm.trans ((same (mapped f (conn a b))).trans (same hb))
    exact Bool.noConfusion eq
  · intro f hf
    have eq := same (hf.1 (v false) (v true) (conn _ _))
    exact Bool.noConfusion eq
