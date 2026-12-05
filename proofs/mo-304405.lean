import OMAStatements.S_mo_304405
import Mathlib
open OMA.S_mo_304405 CategoryTheory
namespace OMA.AmbientProof
variable {Y : Type*} [TopologicalSpace Y]
private theorem reflE : Endpoint (Homeomorph.refl Y) := ⟨fun _ => Homeomorph.refl Y, continuous_snd, continuous_snd, rfl, rfl⟩
private theorem compE {g h : Y ≃ₜ Y} (a : Endpoint g) (b : Endpoint h) : Endpoint (g.trans h) := by
  obtain ⟨G,c,d,i,j⟩ := a
  obtain ⟨H,k,l,m,n⟩ := b
  refine ⟨fun t => (G t).trans (H t), k.comp (continuous_fst.prodMk c), d.comp (continuous_fst.prodMk l), ?_, ?_⟩
  · change (G 0).trans (H 0) = _
    rw [i,m]; rfl
  · change (G 1).trans (H 1) = _
    rw [j,n]
private theorem invE {g : Y ≃ₜ Y} (a : Endpoint g) : Endpoint g.symm := by
  obtain ⟨G,c,d,i,j⟩ := a
  refine ⟨fun t => (G t).symm,d,c,?_,?_⟩
  · simpa using congrArg Homeomorph.symm i
  · simpa using congrArg Homeomorph.symm j
private def grp (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Groupoid (Emb X Y) where
  Hom e f := {h : Y ≃ₜ Y // Endpoint h ∧ ∀ x, h (e.val x) = f.val x}
  id e := ⟨Homeomorph.refl Y,reflE,fun _ => rfl⟩
  comp a b := ⟨a.val.trans b.val,compE a.property.1 b.property.1,fun x => (congrArg b.val (a.property.2 x)).trans (b.property.2 x)⟩
  inv a := ⟨a.val.symm,invE a.property.1,fun x => a.val.symm_apply_eq.mpr (a.property.2 x).symm⟩
  id_comp _ := Subtype.ext (Homeomorph.ext fun _ => rfl)
  comp_id _ := Subtype.ext (Homeomorph.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (Homeomorph.ext fun _ => rfl)
  inv_comp a := Subtype.ext (Homeomorph.ext fun x => a.val.apply_symm_apply x)
  comp_inv a := Subtype.ext (Homeomorph.ext fun x => a.val.symm_apply_apply x)
end OMA.AmbientProof
open OMA.AmbientProof
theorem OMA.solution : type_of% @OMA.S_mo_304405.main := by
  intro X Y _ _
  refine ⟨grp X Y, ?_⟩
  letI := grp X Y
  intro e f
  constructor
  · rintro ⟨i⟩
    exact ⟨i.hom.val,i.hom.property⟩
  · rintro ⟨h,p⟩
    let a : e ⟶ f := ⟨h,p⟩
    exact ⟨asIso a⟩
