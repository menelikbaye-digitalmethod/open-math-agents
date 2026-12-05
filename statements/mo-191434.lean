import Mathlib
/-! # Gluings and collages along profunctors
https://mathoverflow.net/questions/191434 -/
namespace OMA.S_mo_191434
open CategoryTheory Opposite
universe u v
variable {C D T : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} T]
structure Gl (P : Cᵒᵖ ⥤ D ⥤ Type v) where
  c : C
  d : D
  a : (P.obj (op c)).obj d
structure Sq {P : Cᵒᵖ ⥤ D ⥤ Type v} (x y : Gl P) where
  l : x.c ⟶ y.c
  r : x.d ⟶ y.d
  w : (P.map l.op).app y.d y.a = (P.obj (op x.c)).map r x.a
instance {P : Cᵒᵖ ⥤ D ⥤ Type v} : Category (Gl P) where
  Hom := Sq
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp {x y z} f g := ⟨f.l ≫ g.l, f.r ≫ g.r, by
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
    have hn := congrArg (fun q => q y.a) ((P.map f.l.op).naturality g.r)
    simp only [types_comp_apply] at hn
    rw [g.w, hn, f.w]⟩
  id_comp := by intros; congr 1 <;> simp
  comp_id := by intros; congr 1 <;> simp
  assoc := by intros; congr 1 <;> simp [Category.assoc]
theorem main : ∀ (P : Cᵒᵖ ⥤ D ⥤ Type v) (i : C ⥤ T) (j : D ⥤ T)
    (e : ∀ c d, (P.obj (op c)).obj d ≃ (i.obj c ⟶ j.obj d)),
    (∀ {c c' : C} (u : c ⟶ c') (d : D) (b : (P.obj (op c')).obj d),
      e c d ((P.map u.op).app d b) = i.map u ≫ e c' d b) →
    (∀ (c : C) {d d' : D} (v : d ⟶ d') (a : (P.obj (op c)).obj d),
      e c d' ((P.obj (op c)).map v a) = e c d a ≫ j.map v) →
    ∃ F : Gl P ⥤ Comma i j, Function.Bijective F.obj ∧
      (∀ x y, Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y))) ∧
      (∀ x, F.obj x = ⟨x.c, x.d, e _ _ x.a⟩) ∧
      ∀ {x y} (s : x ⟶ y), HEq (F.map s).left s.l ∧ HEq (F.map s).right s.r := by sorry
end OMA.S_mo_191434
