import Mathlib

/-!
# Localization of a double category

Let `C = (C₀, C₁, id, s, t, ∘)` be a strict double category, i.e. a category object in the
category of small categories, where we may further assume that `C₀` is a groupoid.
Let `W` be a class of morphisms in `C₁` whose elements are sent to isomorphisms by `s` and `t`,
containing the horizontal identity morphisms `id(f)` for all morphisms `f` of `C₀`, and preserved
by horizontal composition `∘`.

Question: does there always exist a (not necessarily small) localization double category `C[W]`
with the universal property of localization of double categories at `W`, together with a double
functor `Q : C → C[W]` whose object-level component `Q₀ : C₀ ⥤ C[W]₀` is an equivalence and whose
morphism-level component `Q₁ : C₁ ⥤ C[W]₁` is a localization of `C₁` at `W`?

Equivalently, does the localization functor `(B, W) ↦ B[W]` from small categories equipped with
classes of morphisms to large categories preserve category objects?

Source: https://mathoverflow.net/questions/423036
Credit: @Andyi955
-/

namespace OMA.S_mo_423036

open CategoryTheory

universe u u' u''

/-- Objects of the strict pullback category `C₁ ×_{C₀} C₁` of `tgt` and `src`. -/
structure ComposableObj {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) where
  fst : C₁
  snd : C₁
  eq : tgt.obj fst = src.obj snd

/-- Morphisms of the strict pullback category `C₁ ×_{C₀} C₁`. -/
structure ComposableHom {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    {src tgt : C₁ ⥤ C₀} (p q : ComposableObj src tgt) where
  fst : p.fst ⟶ q.fst
  snd : p.snd ⟶ q.snd
  eq : tgt.map fst ≫ eqToHom q.eq = eqToHom p.eq ≫ src.map snd

instance {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : Category.{u} (ComposableObj src tgt) where
  Hom := ComposableHom
  id p := ⟨𝟙 p.fst, 𝟙 p.snd, by simp⟩
  comp f g :=
    ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [g.eq, ← Category.assoc, f.eq, Category.assoc]⟩
  id_comp f := by
    cases f
    simp
  comp_id f := by
    cases f
    simp
  assoc f g h := by
    cases f
    cases g
    cases h
    simp

/-- First projection `C₁ ×_{C₀} C₁ ⥤ C₁`. -/
def fstProj {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : ComposableObj src tgt ⥤ C₁ where
  obj p := p.fst
  map f := f.fst

/-- Second projection `C₁ ×_{C₀} C₁ ⥤ C₁`. -/
def sndProj {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : ComposableObj src tgt ⥤ C₁ where
  obj p := p.snd
  map f := f.snd

/-- Objects of the strict fiber product `C₁ ×_{C₀} C₁ ×_{C₀} C₁`. -/
structure ComposableTriple {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) where
  fst : C₁
  snd : C₁
  trd : C₁
  eq₁₂ : tgt.obj fst = src.obj snd
  eq₂₃ : tgt.obj snd = src.obj trd

/-- Morphisms of the strict fiber product `C₁ ×_{C₀} C₁ ×_{C₀} C₁`. -/
structure ComposableTripleHom {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    {src tgt : C₁ ⥤ C₀} (p q : ComposableTriple src tgt) where
  fst : p.fst ⟶ q.fst
  snd : p.snd ⟶ q.snd
  trd : p.trd ⟶ q.trd
  eq₁₂ : tgt.map fst ≫ eqToHom q.eq₁₂ = eqToHom p.eq₁₂ ≫ src.map snd
  eq₂₃ : tgt.map snd ≫ eqToHom q.eq₂₃ = eqToHom p.eq₂₃ ≫ src.map trd

instance {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : Category.{u} (ComposableTriple src tgt) where
  Hom := ComposableTripleHom
  id p := ⟨𝟙 p.fst, 𝟙 p.snd, 𝟙 p.trd, by simp, by simp⟩
  comp f g :=
    ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, f.trd ≫ g.trd,
      by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [g.eq₁₂, ← Category.assoc, f.eq₁₂, Category.assoc],
      by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [g.eq₂₃, ← Category.assoc, f.eq₂₃, Category.assoc]⟩
  id_comp f := by
    cases f
    simp
  comp_id f := by
    cases f
    simp
  assoc f g h := by
    cases f
    cases g
    cases h
    simp

/-- Projection of the first two components of a composable triple. -/
def triplePair₁₂ {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : ComposableTriple src tgt ⥤ ComposableObj src tgt where
  obj p := ⟨p.fst, p.snd, p.eq₁₂⟩
  map f := ⟨f.fst, f.snd, f.eq₁₂⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection of the last two components of a composable triple. -/
def triplePair₂₃ {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) : ComposableTriple src tgt ⥤ ComposableObj src tgt where
  obj p := ⟨p.snd, p.trd, p.eq₂₃⟩
  map f := ⟨f.snd, f.trd, f.eq₂₃⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `x ↦ (idF (src x), x)` from `C₁` into `C₁ ×_{C₀} C₁`. -/
def leftUnitFunctor {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) (idF : C₀ ⥤ C₁) (hid : idF ⋙ tgt = 𝟭 C₀) :
    C₁ ⥤ ComposableObj src tgt where
  obj x := ⟨idF.obj (src.obj x), x, congrArg (fun F => F.obj (src.obj x)) hid⟩
  map f :=
    ⟨idF.map (src.map f), f, by
      have h := CategoryTheory.Functor.congr_hom hid (src.map f)
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
      rw [h]
      simp⟩
  map_id x := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨by simp, trivial⟩
  map_comp f g := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨by simp, trivial⟩

/-- The functor `x ↦ (x, idF (tgt x))` from `C₁` into `C₁ ×_{C₀} C₁`. -/
def rightUnitFunctor {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) (idF : C₀ ⥤ C₁) (hid : idF ⋙ src = 𝟭 C₀) :
    C₁ ⥤ ComposableObj src tgt where
  obj x := ⟨x, idF.obj (tgt.obj x), (congrArg (fun F => F.obj (tgt.obj x)) hid).symm⟩
  map f :=
    ⟨f, idF.map (tgt.map f), by
      have h := CategoryTheory.Functor.congr_hom hid (tgt.map f)
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
      rw [h]
      simp⟩
  map_id x := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨trivial, by simp⟩
  map_comp f g := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨trivial, by simp⟩

/-- The functor `(x, y, z) ↦ (x ∘ y, z)` from `C₁ ×_{C₀} C₁ ×_{C₀} C₁` into `C₁ ×_{C₀} C₁`. -/
def assocLeftFunctor {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) (comp : ComposableObj src tgt ⥤ C₁)
    (hcomp : comp ⋙ tgt = sndProj src tgt ⋙ tgt) :
    ComposableTriple src tgt ⥤ ComposableObj src tgt where
  obj p :=
    ⟨comp.obj ((triplePair₁₂ src tgt).obj p), p.trd,
      (congrArg (fun F => F.obj ((triplePair₁₂ src tgt).obj p)) hcomp).trans p.eq₂₃⟩
  map {p q} f :=
    ⟨comp.map ((triplePair₁₂ src tgt).map f), f.trd, by
      have h := CategoryTheory.Functor.congr_hom hcomp ((triplePair₁₂ src tgt).map f)
      have hp : tgt.obj (comp.obj ((triplePair₁₂ src tgt).obj p)) = tgt.obj p.snd :=
        congrArg (fun F => F.obj ((triplePair₁₂ src tgt).obj p)) hcomp
      have hq : tgt.obj (comp.obj ((triplePair₁₂ src tgt).obj q)) = tgt.obj q.snd :=
        congrArg (fun F => F.obj ((triplePair₁₂ src tgt).obj q)) hcomp
      change tgt.map (comp.map ((triplePair₁₂ src tgt).map f)) ≫ eqToHom (hq.trans q.eq₂₃) =
        eqToHom (hp.trans p.eq₂₃) ≫ src.map f.trd
      have h' : tgt.map (comp.map ((triplePair₁₂ src tgt).map f)) =
          eqToHom hp ≫ tgt.map f.snd ≫ eqToHom hq.symm := h
      rw [h', ← eqToHom_trans hq q.eq₂₃, ← eqToHom_trans hp p.eq₂₃]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom hq.symm), eqToHom_trans, eqToHom_refl, Category.id_comp,
        f.eq₂₃]⟩
  map_id p := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨by simp, rfl⟩
  map_comp f g := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨by simp, rfl⟩

/-- The functor `(x, y, z) ↦ (x, y ∘ z)` from `C₁ ×_{C₀} C₁ ×_{C₀} C₁` into `C₁ ×_{C₀} C₁`. -/
def assocRightFunctor {C₀ : Type u} [Category.{u} C₀] {C₁ : Type u} [Category.{u} C₁]
    (src tgt : C₁ ⥤ C₀) (comp : ComposableObj src tgt ⥤ C₁)
    (hcomp : comp ⋙ src = fstProj src tgt ⋙ src) :
    ComposableTriple src tgt ⥤ ComposableObj src tgt where
  obj p :=
    ⟨p.fst, comp.obj ((triplePair₂₃ src tgt).obj p),
      p.eq₁₂.trans (congrArg (fun F => F.obj ((triplePair₂₃ src tgt).obj p)) hcomp).symm⟩
  map {p q} f :=
    ⟨f.fst, comp.map ((triplePair₂₃ src tgt).map f), by
      have h := CategoryTheory.Functor.congr_hom hcomp ((triplePair₂₃ src tgt).map f)
      have hp : src.obj (comp.obj ((triplePair₂₃ src tgt).obj p)) = src.obj p.snd :=
        congrArg (fun F => F.obj ((triplePair₂₃ src tgt).obj p)) hcomp
      have hq : src.obj (comp.obj ((triplePair₂₃ src tgt).obj q)) = src.obj q.snd :=
        congrArg (fun F => F.obj ((triplePair₂₃ src tgt).obj q)) hcomp
      change tgt.map f.fst ≫ eqToHom (q.eq₁₂.trans hq.symm) =
        eqToHom (p.eq₁₂.trans hp.symm) ≫ src.map (comp.map ((triplePair₂₃ src tgt).map f))
      have h' : src.map (comp.map ((triplePair₂₃ src tgt).map f)) =
          eqToHom hp ≫ src.map f.snd ≫ eqToHom hq.symm := h
      have hq1 : eqToHom (q.eq₁₂.trans hq.symm) = eqToHom q.eq₁₂ ≫ eqToHom hq.symm :=
        (eqToHom_trans q.eq₁₂ hq.symm).symm
      have hp1 : eqToHom (p.eq₁₂.trans hp.symm) = eqToHom p.eq₁₂ ≫ eqToHom hp.symm :=
        (eqToHom_trans p.eq₁₂ hp.symm).symm
      rw [h', hq1, hp1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (tgt.map f.fst), f.eq₁₂, Category.assoc]⟩
  map_id p := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨rfl, by simp⟩
  map_comp f g := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨rfl, by simp⟩

/-- A strict double category, i.e. a category object `(C₀, C₁, idF, src, tgt, comp)` in `Cat`. -/
structure DoubleCategory where
  C₀ : Type u
  cat₀ : Category.{u} C₀
  C₁ : Type u
  cat₁ : Category.{u} C₁
  src : @CategoryTheory.Functor C₁ cat₁ C₀ cat₀
  tgt : @CategoryTheory.Functor C₁ cat₁ C₀ cat₀
  idF : @CategoryTheory.Functor C₀ cat₀ C₁ cat₁
  comp : @CategoryTheory.Functor (ComposableObj (C₀ := C₀) (C₁ := C₁) src tgt) _ C₁ cat₁
  idF_src : idF ⋙ src = 𝟭 C₀
  idF_tgt : idF ⋙ tgt = 𝟭 C₀
  comp_src : comp ⋙ src = fstProj src tgt ⋙ src
  comp_tgt : comp ⋙ tgt = sndProj src tgt ⋙ tgt
  left_unit : leftUnitFunctor src tgt idF idF_tgt ⋙ comp = 𝟭 C₁
  right_unit : rightUnitFunctor src tgt idF idF_src ⋙ comp = 𝟭 C₁
  assoc : assocLeftFunctor src tgt comp comp_tgt ⋙ comp =
          assocRightFunctor src tgt comp comp_src ⋙ comp

instance (C : DoubleCategory.{u}) : Category.{u} C.C₀ := C.cat₀
instance (C : DoubleCategory.{u}) : Category.{u} C.C₁ := C.cat₁

/-- The functor on strict pullbacks `C₁ ×_{C₀} C₁ ⥤ D₁ ×_{D₀} D₁` induced by `(F₀, F₁)`. -/
def mapComposableObj (C : DoubleCategory.{u}) (D : DoubleCategory.{u'})
    (F₀ : C.C₀ ⥤ D.C₀) (F₁ : C.C₁ ⥤ D.C₁)
    (hsrc : F₁ ⋙ D.src = C.src ⋙ F₀) (htgt : F₁ ⋙ D.tgt = C.tgt ⋙ F₀) :
    ComposableObj C.src C.tgt ⥤ ComposableObj D.src D.tgt where
  obj p :=
    ⟨F₁.obj p.fst, F₁.obj p.snd,
      (congrArg (fun F => F.obj p.fst) htgt).trans
        ((congrArg F₀.obj p.eq).trans (congrArg (fun F => F.obj p.snd) hsrc).symm)⟩
  map {p q} f :=
    ⟨F₁.map f.fst, F₁.map f.snd, by
      have htp : D.tgt.obj (F₁.obj p.fst) = F₀.obj (C.tgt.obj p.fst) :=
        congrArg (fun F => F.obj p.fst) htgt
      have htq : D.tgt.obj (F₁.obj q.fst) = F₀.obj (C.tgt.obj q.fst) :=
        congrArg (fun F => F.obj q.fst) htgt
      have hsp : D.src.obj (F₁.obj p.snd) = F₀.obj (C.src.obj p.snd) :=
        congrArg (fun F => F.obj p.snd) hsrc
      have hsq : D.src.obj (F₁.obj q.snd) = F₀.obj (C.src.obj q.snd) :=
        congrArg (fun F => F.obj q.snd) hsrc
      have ht : D.tgt.map (F₁.map f.fst) =
          eqToHom htp ≫ F₀.map (C.tgt.map f.fst) ≫ eqToHom htq.symm :=
        CategoryTheory.Functor.congr_hom htgt f.fst
      have hs : D.src.map (F₁.map f.snd) =
          eqToHom hsp ≫ F₀.map (C.src.map f.snd) ≫ eqToHom hsq.symm :=
        CategoryTheory.Functor.congr_hom hsrc f.snd
      have hfeq : F₀.map (C.tgt.map f.fst) ≫ eqToHom (congrArg F₀.obj q.eq) =
          eqToHom (congrArg F₀.obj p.eq) ≫ F₀.map (C.src.map f.snd) := by
        simpa [CategoryTheory.Functor.map_comp, eqToHom_map] using congrArg F₀.map f.eq
      change D.tgt.map (F₁.map f.fst) ≫ eqToHom (htq.trans ((congrArg F₀.obj q.eq).trans hsq.symm)) =
        eqToHom (htp.trans ((congrArg F₀.obj p.eq).trans hsp.symm)) ≫ D.src.map (F₁.map f.snd)
      have hq1 : eqToHom (htq.trans ((congrArg F₀.obj q.eq).trans hsq.symm)) =
          eqToHom htq ≫ eqToHom (congrArg F₀.obj q.eq) ≫ eqToHom hsq.symm := by
        simp only [eqToHom_trans]
      have hp1 : eqToHom (htp.trans ((congrArg F₀.obj p.eq).trans hsp.symm)) =
          eqToHom htp ≫ eqToHom (congrArg F₀.obj p.eq) ≫ eqToHom hsp.symm := by
        simp only [eqToHom_trans]
      rw [ht, hs, hq1, hp1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% hfeq]⟩
  map_id p := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨F₁.map_id p.fst, F₁.map_id p.snd⟩
  map_comp f g := by
    change ComposableHom.mk _ _ _ = ComposableHom.mk _ _ _
    simp only [ComposableHom.mk.injEq]
    exact ⟨F₁.map_comp f.fst g.fst, F₁.map_comp f.snd g.snd⟩

/-- A strict double functor between double categories. -/
structure DoubleFunctor (C : DoubleCategory.{u}) (D : DoubleCategory.{u'}) where
  F₀ : C.C₀ ⥤ D.C₀
  F₁ : C.C₁ ⥤ D.C₁
  map_src : F₁ ⋙ D.src = C.src ⋙ F₀
  map_tgt : F₁ ⋙ D.tgt = C.tgt ⋙ F₀
  map_id : C.idF ⋙ F₁ = F₀ ⋙ D.idF
  map_comp : mapComposableObj C D F₀ F₁ map_src map_tgt ⋙ D.comp = C.comp ⋙ F₁

/-- Composition of strict double functors. -/
def DoubleFunctor.comp {C : DoubleCategory.{u}} {D : DoubleCategory.{u'}}
    {E : DoubleCategory.{u''}}
    (G : DoubleFunctor C D) (H : DoubleFunctor D E) : DoubleFunctor C E where
  F₀ := G.F₀ ⋙ H.F₀
  F₁ := G.F₁ ⋙ H.F₁
  map_src := by
    rw [Functor.assoc, H.map_src, ← Functor.assoc, G.map_src, Functor.assoc]
  map_tgt := by
    rw [Functor.assoc, H.map_tgt, ← Functor.assoc, G.map_tgt, Functor.assoc]
  map_id := by
    rw [← Functor.assoc, G.map_id, Functor.assoc, H.map_id, ← Functor.assoc]
  map_comp := by
    have hmap :
        mapComposableObj C E (G.F₀ ⋙ H.F₀) (G.F₁ ⋙ H.F₁)
          (by rw [Functor.assoc, H.map_src, ← Functor.assoc, G.map_src, Functor.assoc])
          (by rw [Functor.assoc, H.map_tgt, ← Functor.assoc, G.map_tgt, Functor.assoc]) =
        mapComposableObj C D G.F₀ G.F₁ G.map_src G.map_tgt ⋙
          mapComposableObj D E H.F₀ H.F₁ H.map_src H.map_tgt := rfl
    rw [hmap, Functor.assoc, H.map_comp, ← Functor.assoc, G.map_comp, Functor.assoc]

/-- Does every small double category `C` (with `C₀` a groupoid) and class `W` of morphisms in `C₁`
sent to isomorphisms by `src` and `tgt`, containing `idF(f)` for all morphisms `f` of `C₀`, and
closed under horizontal composition admit a (not necessarily small) localization double category
`D` with universal double functor `Q : C → D` such that `Q₀` is an equivalence and `Q₁` is a
localization of `C₁` at `W`? -/
theorem main :
    ∀ (C : DoubleCategory.{0}) [Groupoid.{0, 0} C.C₀] (W : MorphismProperty C.C₁),
      (∀ ⦃X Y : C.C₁⦄ (f : X ⟶ Y), W f → IsIso (C.src.map f) ∧ IsIso (C.tgt.map f)) →
      (∀ ⦃X Y : C.C₀⦄ (f : X ⟶ Y), W (C.idF.map f)) →
      (∀ ⦃p q : ComposableObj C.src C.tgt⦄ (α : p ⟶ q),
        W α.fst → W α.snd → W (C.comp.map α)) →
      ∃ (D : DoubleCategory.{1}) (Q : DoubleFunctor C D),
        Q.F₀.IsEquivalence ∧
        Q.F₁.IsLocalization W ∧
        ∀ (E : DoubleCategory.{1}) (G : DoubleFunctor C E),
          W.IsInvertedBy G.F₁ →
          ∃! (H : DoubleFunctor D E), DoubleFunctor.comp Q H = G := by
  sorry

end OMA.S_mo_423036
