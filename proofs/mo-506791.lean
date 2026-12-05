import OMAStatements.S_mo_506791
import Mathlib

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_506791

universe u

namespace OMA.P_mo_506791

private theorem map_ext {X Y : Family.{u}} {f g : FamilyMap X Y}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem map_at {X Y : Family.{u}} {f g : X ⟶ Y}
    (h : f = g) (i : X.index) : f.toFun i = g.toFun i :=
  congrArg (fun f : X ⟶ Y => f.toFun i) h

private def sumObj {J : Type u} (F : Discrete J ⥤ Family.{u}) : Family.{u} :=
  ⟨Σ j : J, (F.obj ⟨j⟩).index, fun p => (F.obj ⟨p.1⟩).label p.2⟩

private def sumInclusion {J : Type u} (F : Discrete J ⥤ Family.{u}) (j : Discrete J) :
    F.obj j ⟶ sumObj F :=
  ⟨fun i => Sigma.mk j.as i, fun _ => le_rfl⟩

private def sumCocone {J : Type u} (F : Discrete J ⥤ Family.{u}) : Cocone F where
  pt := sumObj F
  ι := Discrete.natTrans (by
    intro j
    change F.obj j ⟶ sumObj F
    exact sumInclusion F j)

private def sumColimit {J : Type u} (F : Discrete J ⥤ Family.{u}) :
    IsColimit (sumCocone F) where
  desc s := by
    change sumObj F ⟶ s.pt
    exact ⟨fun p => (s.ι.app ⟨p.1⟩).toFun p.2,
      fun p => (s.ι.app ⟨p.1⟩).label_le p.2⟩
  fac s j := by cases j; rfl
  uniq s f h := by
    apply map_ext
    intro ⟨j, i⟩
    exact map_at (h ⟨j⟩) i

private theorem all_coproducts : HasCoproducts.{u} Family.{u} :=
  fun _ => ⟨fun F => HasColimit.mk ⟨sumCocone F, sumColimit F⟩⟩

private theorem steps_id : steps.{u}.ContainsIdentities where
  id_mem X := ⟨Function.bijective_id, fun i => by change X.label i ≤ X.label i + 1; omega⟩

private theorem iso_indices {X Y : Family.{u}} (e : X ≅ Y) :
    Function.Bijective e.hom.toFun ∧ ∀ i, Y.label (e.hom.toFun i) = X.label i := by
  have hLeft : Function.LeftInverse e.inv.toFun e.hom.toFun :=
    fun i => map_at e.hom_inv_id i
  have hRight : Function.RightInverse e.inv.toFun e.hom.toFun :=
    fun j => map_at e.inv_hom_id j
  refine ⟨⟨hLeft.injective, hRight.surjective⟩, fun i => le_antisymm (e.hom.label_le i) ?_⟩
  simpa only [hLeft i] using e.inv.label_le (e.hom.toFun i)

private def sumMap {J : Type u} {F G : Discrete J ⥤ Family.{u}} (f : F ⟶ G) :
    sumObj F ⟶ sumObj G :=
  ⟨fun p => ⟨p.1, (f.app ⟨p.1⟩).toFun p.2⟩, fun p => (f.app ⟨p.1⟩).label_le p.2⟩

private theorem sumMap_steps {J : Type u} {F G : Discrete J ⥤ Family.{u}}
    (f : F ⟶ G) (hf : ∀ j, steps (f.app j)) : steps (sumMap f) := by
  classical
  let e (j : J) := Equiv.ofBijective (f.app ⟨j⟩).toFun (hf ⟨j⟩).1
  exact ⟨(Equiv.sigmaCongrRight e).bijective, fun p => (hf ⟨p.1⟩).2 p.2⟩

private theorem closed_under_coproducts : steps.{u}.IsStableUnderCoproducts.{u} where
  isStableUnderCoproductsOfShape J := by
    constructor
    intro F G c d hc hd f hf g hg
    let e : sumObj F ≅ c.pt := (sumColimit F).coconePointUniqueUpToIso hc
    let e' : sumObj G ≅ d.pt := (sumColimit G).coconePointUniqueUpToIso hd
    have comm : e.hom ≫ g = sumMap f ≫ e'.hom := by
      apply (sumColimit F).hom_ext
      rintro ⟨j⟩
      change sumInclusion F ⟨j⟩ ≫ (e.hom ≫ g) =
        sumInclusion F ⟨j⟩ ≫ (sumMap f ≫ e'.hom)
      have hMap : sumInclusion F ⟨j⟩ ≫ sumMap f =
          f.app ⟨j⟩ ≫ sumInclusion G ⟨j⟩ := map_ext (fun _ => rfl)
      have hLeft : sumInclusion F ⟨j⟩ ≫ e.hom = c.ι.app ⟨j⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (sumColimit F) hc ⟨j⟩
      have hRight : sumInclusion G ⟨j⟩ ≫ e'.hom = d.ι.app ⟨j⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (sumColimit G) hd ⟨j⟩
      calc
        sumInclusion F ⟨j⟩ ≫ (e.hom ≫ g) = c.ι.app ⟨j⟩ ≫ g := by
          rw [← Category.assoc, hLeft]
        _ = f.app ⟨j⟩ ≫ d.ι.app ⟨j⟩ := hg _
        _ = sumInclusion F ⟨j⟩ ≫ (sumMap f ≫ e'.hom) := by
          rw [← Category.assoc, hMap, Category.assoc, hRight]
    obtain ⟨he, heLabel⟩ := iso_indices e
    obtain ⟨he', heLabel'⟩ := iso_indices e'
    obtain ⟨hs, hsLabel⟩ := sumMap_steps f hf
    have eq (i : (sumObj F).index) :
        g.toFun (e.hom.toFun i) = e'.hom.toFun ((sumMap f).toFun i) := map_at comm i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y h
      obtain ⟨i, rfl⟩ := he.2 x
      obtain ⟨j, rfl⟩ := he.2 y
      rw [eq, eq] at h
      rw [hs.1 (he'.1 h)]
    · intro y
      obtain ⟨z, rfl⟩ := he'.2 y
      obtain ⟨i, rfl⟩ := hs.2 z
      exact ⟨e.hom.toFun i, eq i⟩
    · intro x
      obtain ⟨i, rfl⟩ := he.2 x
      rw [eq, heLabel, heLabel']
      exact hsLabel i

private def shift (X : Family.{u}) (k : ℕ) : Family.{u} :=
  ⟨X.index, fun i => X.label i - k⟩

private def down (X : Family.{u}) (k : ℕ) : X ⟶ shift X k :=
  ⟨id, fun i => by change X.label i - (k : ℤ) ≤ X.label i; omega⟩

private def between (X : Family.{u}) (j k : ℕ) (h : j ≤ k) : shift X j ⟶ shift X k :=
  ⟨id, fun i => by change X.label i - (k : ℤ) ≤ X.label i - (j : ℤ); omega⟩

private theorem down_comp (X : Family.{u}) (j k : ℕ) (h : j ≤ k) :
    down X j ≫ between X j k h = down X k :=
  map_ext (fun _ => rfl)

private theorem down_isIso (X : Family.{u}) (k : ℕ) : IsIso (steps.Q.map (down X k)) := by
  induction k with
  | zero =>
    have h : steps (down X 0) := ⟨Function.bijective_id, fun i => by
      change X.label i ≤ X.label i - (0 : ℤ) + 1
      omega⟩
    exact steps.Q_inverts _ h
  | succ k ih =>
    have h : steps (between X k (k + 1) (Nat.le_succ k)) :=
      ⟨Function.bijective_id, fun i => by
        change X.label i - (k : ℤ) ≤ X.label i - ((k + 1 : ℕ) : ℤ) + 1
        omega⟩
    have := steps.Q_inverts _ h
    rw [← down_comp X k (k + 1) (Nat.le_succ k), Functor.map_comp]
    infer_instance

private def shiftMap {Y Z : Family.{u}} {l : ℕ} (g : Y ⟶ shift Z l) (k : ℕ) :
    shift Y k ⟶ shift Z (l + k) :=
  ⟨g.toFun, fun i => by
    have h := g.label_le i
    change Z.label (g.toFun i) - (l : ℤ) ≤ Y.label i at h
    change Z.label (g.toFun i) - ((l + k : ℕ) : ℤ) ≤ Y.label i - (k : ℤ)
    omega⟩

private abbrev original (X : steps.{u}.Localization) : Family.{u} :=
  (Localization.Construction.objEquiv steps).symm X

-- A finite zigzag admits a single uniform shift of its target.
private def cleared : MorphismProperty steps.{u}.Localization := fun X Y f =>
  ∃ (k : ℕ) (g : original X ⟶ shift (original Y) k),
    f ≫ steps.Q.map (down (original Y) k) = steps.Q.map g

private theorem cleared_comp {X Y Z : steps.{u}.Localization} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : cleared f) (hg : cleared g) : cleared (f ≫ g) := by
  obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv steps).surjective X
  obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv steps).surjective Y
  obtain ⟨Z, rfl⟩ := (Localization.Construction.objEquiv steps).surjective Z
  change steps.Q.obj X ⟶ steps.Q.obj Y at f
  change steps.Q.obj Y ⟶ steps.Q.obj Z at g
  change (∃ (k : ℕ) (a : X ⟶ shift Y k),
    f ≫ steps.Q.map (down Y k) = steps.Q.map a) at hf
  change (∃ (l : ℕ) (b : Y ⟶ shift Z l),
    g ≫ steps.Q.map (down Z l) = steps.Q.map b) at hg
  obtain ⟨k, a, ha⟩ := hf
  obtain ⟨l, b, hb⟩ := hg
  let t := between Z l (l + k) (Nat.le_add_right l k)
  have hsplit : down Z (l + k) = down Z l ≫ t :=
    (down_comp Z l (l + k) (Nat.le_add_right l k)).symm
  have hcomm : b ≫ t = down Y k ≫ shiftMap b k := map_ext (fun _ => rfl)
  refine ⟨l + k, a ≫ shiftMap b k, ?_⟩
  change (f ≫ g) ≫ steps.Q.map (down Z (l + k)) = steps.Q.map (a ≫ shiftMap b k)
  rw [hsplit, Functor.map_comp, Functor.map_comp, Category.assoc,
    ← Category.assoc g, hb, ← Functor.map_comp, hcomm, Functor.map_comp,
    ← Category.assoc f, ha]

private theorem every_cleared : cleared.{u} = ⊤ := by
  classical
  let : cleared.{u}.IsStableUnderComposition :=
    ⟨fun _ _ hf hg => cleared_comp hf hg⟩
  apply Localization.Construction.morphismProperty_eq_top
  · intro X Y f
    exact ⟨0, f ≫ down Y 0, (steps.Q.map_comp f (down Y 0)).symm⟩
  · intro X Y f hf
    let e := Equiv.ofBijective f.toFun hf.1
    let g : Y ⟶ shift X 1 :=
      ⟨e.symm, fun j => by
        have h := hf.2 (e.symm j)
        change X.label (e.symm j) ≤ Y.label (e (e.symm j)) + 1 at h
        rw [e.apply_symm_apply] at h
        change X.label (e.symm j) - (1 : ℤ) ≤ Y.label j
        omega⟩
    have he : f ≫ g = down X 1 := map_ext (fun i => e.symm_apply_apply i)
    refine ⟨1, g, ?_⟩
    change (Localization.Construction.wIso f hf).inv ≫ steps.Q.map (down X 1) = steps.Q.map g
    rw [← he, Functor.map_comp]
    exact (Localization.Construction.wIso f hf).inv_hom_id_assoc _

private theorem normal_form {X Y : Family.{u}} (f : steps.Q.obj X ⟶ steps.Q.obj Y) :
    ∃ (k : ℕ) (g : X ⟶ shift Y k), f ≫ steps.Q.map (down Y k) = steps.Q.map g := by
  have h : cleared f := by rw [every_cleared]; trivial
  exact h

private theorem local_smallness : LocallySmall.{u} steps.{u}.Localization where
  hom_small X Y := by
    classical
    obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv steps).surjective X
    obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv steps).surjective Y
    let decode (p : Σ k : ℕ, X ⟶ shift Y k) : steps.Q.obj X ⟶ steps.Q.obj Y :=
      letI := down_isIso Y p.1
      steps.Q.map p.2 ≫ inv (steps.Q.map (down Y p.1))
    let : Small.{u} (Σ k : ℕ, X ⟶ shift Y k) := small_self _
    suffices hs : Function.Surjective decode from small_of_surjective hs
    intro f
    obtain ⟨k, g, hg⟩ := normal_form f
    have := down_isIso Y k
    refine ⟨⟨k, g⟩, ?_⟩
    change steps.Q.map g ≫ inv (steps.Q.map (down Y k)) = f
    rw [← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem no_coproduct_preservation :
    ¬ PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) steps.{u}.Q := by
  intro h
  let Z : Family.{u} := ⟨PUnit, fun _ => 0⟩
  let F : Discrete (ULift.{u} ℕ) ⥤ Family.{u} := Discrete.functor (fun n => shift Z n.down)
  let t : Cocone (F ⋙ steps.Q) :=
    { pt := steps.Q.obj Z
      ι := Discrete.natTrans (fun ⟨n⟩ =>
        letI := down_isIso Z n.down
        inv (steps.Q.map (down Z n.down))) }
  let f : steps.Q.obj (sumCocone F).pt ⟶ steps.Q.obj Z :=
    (isColimitOfPreserves steps.Q (sumColimit F)).desc t
  obtain ⟨k, g, _⟩ := normal_form f
  have bad := g.label_le ⟨⟨k + 1⟩, PUnit.unit⟩
  change (0 : ℤ) - (k : ℤ) ≤ 0 - ((k + 1 : ℕ) : ℤ) at bad
  omega

end OMA.P_mo_506791

open OMA.P_mo_506791 in
theorem OMA.solution : type_of% @OMA.S_mo_506791.main := by
  exact ⟨all_coproducts, steps_id, closed_under_coproducts, local_smallness,
    no_coproduct_preservation⟩
