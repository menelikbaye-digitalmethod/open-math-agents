import OMAStatements.S_mo_407291
import Mathlib
open CategoryTheory Opposite OMA.S_mo_407291
universe u v
variable {W X Y V : Type u} [Category.{v} W] [Category.{v} X] [Category.{v} Y] [Category.{v} V]
private theorem compA {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C × D ⥤ Type v) {a b c : C} {x y z : D} (f : a ⟶ b) (g : b ⟶ c) (h : x ⟶ y) (i : y ⟶ z) (p : F.obj (a,x)) : act F g i (act F f h p) = act F (f ≫ g) (h ≫ i) p := (F.map_comp_apply (X := (a,x)) (Y := (b,y)) (Z := (c,z)) (f,h) (g,i) p).symm
private theorem idA {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C × D ⥤ Type v) {a : C} {x : D} (p : F.obj (a,x)) : act F (𝟙 _) (𝟙 _) p = p := F.map_id_apply (a,x) p
private def l (P : Wᵒᵖ × Y ⥤ Type v) (L : X ⥤ W) (z : Xᵒᵖ × Y) : LC P L z ≃ (A P L).obj z where
 toFun := Quot.lift (fun s => act P s.2.1.op (𝟙 _) s.2.2) (by rintro _ _ ⟨h,a,p⟩; simp [compA])
 invFun p := Quot.mk _ ⟨_,𝟙 _,p⟩
 left_inv := by rintro ⟨w,a,p⟩; symm; simpa using Quot.sound (Slide.move (P := P) (L := L) (z := z) a (𝟙 _) p)
 right_inv := by intro p; simpa using idA P p
private def r (Q : Xᵒᵖ × V ⥤ Type v) (R : Y ⥤ V) (z : Xᵒᵖ × Y) : RC Q R z ≃ (B Q R).obj z where
 toFun := Quot.lift (fun s => act Q (𝟙 _) s.2.2 s.2.1) (by rintro _ _ ⟨h,q,b⟩; simp [compA])
 invFun q := Quot.mk _ ⟨_,q,𝟙 _⟩
 left_inv := by rintro ⟨t,q,b⟩; symm; simpa using Quot.sound (Shift.move (Q := Q) (R := R) (z := z) b q (𝟙 _))
 right_inv := by intro q; exact idA Q q

theorem OMA.solution : type_of% @OMA.S_mo_407291.main := by
 intro W X Y V _ _ _ _ P Q L R
 constructor
 · rintro ⟨i⟩
   refine ⟨fun z => ((l P L z).trans (i.app z).toEquiv).trans (r Q R z).symm, ?_⟩
   intro z z' f w a p t q b h
   apply (r Q R z').injective
   have hh := congrArg (r Q R z) h
   simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hh ⊢
   change i.hom.app z (act P a.op (𝟙 z.2) p) = act Q (𝟙 z.1) b q at hh
   change i.hom.app z' (act P ((L.map f.1.unop ≫ a).op) (𝟙 z'.2) (act P (𝟙 _) f.2 p)) = act Q (𝟙 z'.1) (b ≫ R.map f.2) (act Q f.1 (𝟙 t) q)
   have n := (i.hom.naturality_apply f (act P a.op (𝟙 z.2) p)).trans (congrArg (act Q f.1 (R.map f.2)) hh)
   change i.hom.app z' (act P ((L.map f.1.unop).op) f.2 (act P a.op (𝟙 z.2) p)) = act Q f.1 (R.map f.2) (act Q (𝟙 z.1) b q) at n
   simpa [compA] using n
 · rintro ⟨e,h⟩
   refine ⟨NatIso.ofComponents (fun z => (((l P L z).symm.trans (e z)).trans (r Q R z)).toIso) ?_⟩
   intro z z' f
   ext p
   change r Q R z' (e z' ((l P L z').symm (act P ((L.map f.1.unop).op) f.2 p))) = act Q f.1 (R.map f.2) (r Q R z (e z ((l P L z).symm p)))
   generalize he : e z ((l P L z).symm p) = s
   induction s using Quot.ind with | _ s =>
    obtain ⟨t,q,b⟩ := s
    have hh := h f _ (𝟙 _) p t q b he
    have hh' := congrArg (r Q R z') hh
    have eqLeft := (l P L z').symm_apply_apply (Quot.mk _ ⟨_,L.map f.1.unop ≫ 𝟙 _,act P (𝟙 _) f.2 p⟩)
    change (l P L z').symm (act P _ (𝟙 _) (act P (𝟙 _) f.2 p)) = _ at eqLeft
    simp [compA] at eqLeft
    change _ = act Q (𝟙 _) (b ≫ R.map f.2) (act Q f.1 (𝟙 _) q) at hh'
    change _ = act Q f.1 (R.map f.2) (act Q (𝟙 _) b q)
    simp [compA] at hh' ⊢
    rw [eqLeft]
    simpa using hh'
