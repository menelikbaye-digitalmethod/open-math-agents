import OMAStatements.S_mo_281351
import Mathlib

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_281351

namespace OMA.P_mo_281351

universe u u' v v'

private theorem compatible_iff {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) {B X : D} {I : C}
    (q : U.obj B ⟶ I) (h : B ⟶ X) (j : F.obj I ⟶ X) :
    adj.counit.app B ≫ h = F.map q ≫ j ↔ q ≫ adj.homEquiv I X j = U.map h := by
  have hc : adj.homEquiv (U.obj B) B (adj.counit.app B) = 𝟙 (U.obj B) := by
    rw [← adj.homEquiv_symm_id B, Equiv.apply_symm_apply]
  have hAdj := adj.homEquiv_naturality_left_square_iff q j (adj.counit.app B) h
  change (q ≫ adj.homEquiv I X j =
      adj.homEquiv (U.obj B) B (adj.counit.app B) ≫ U.map h) ↔
      F.map q ≫ j = adj.counit.app B ≫ h at hAdj
  rw [hc, Category.id_comp] at hAdj
  exact ⟨fun w => hAdj.mpr w.symm, fun w => (hAdj.mp w).symm⟩

end OMA.P_mo_281351

open OMA.P_mo_281351

theorem OMA.solution : type_of% @OMA.S_mo_281351.main := by
  intro C D _ _ F U _ adj B I q _
  have right_unique {X : D} {h : B ⟶ X} {r s : F.obj I ⟶ X}
      (hr : adj.counit.app B ≫ h = F.map q ≫ r)
      (hs : adj.counit.app B ≫ h = F.map q ≫ s) : r = s := by
    apply (adj.homEquiv I X).injective
    exact (cancel_epi q).mp
      (((compatible_iff adj q h r).mp hr).trans ((compatible_iff adj q h s).mp hs).symm)
  constructor
  · rintro ⟨P, p, ⟨k, hk⟩, hp⟩
    let i := (adj.homEquiv I P).symm k
    have w : adj.counit.app B ≫ p = F.map q ≫ i :=
      (compatible_iff adj q p i).mpr (by simpa only [i, Equiv.apply_symm_apply] using hk)
    refine (IsPushout.mk' w ?_ ?_).hasPushout
    · intro X d e heq _
      have he : Admissible U q (p ≫ e) :=
        ⟨k ≫ U.map e, by rw [← Category.assoc, hk, U.map_comp]⟩
      exact (hp X (p ≫ e) he).unique heq rfl
    · intro X h j hj
      have hh : Admissible U q h := ⟨adj.homEquiv I X j, (compatible_iff adj q h j).mp hj⟩
      obtain ⟨d, hd, _⟩ := hp X h hh
      refine ⟨d, hd, right_unique ?_ hj⟩
      rw [← Category.assoc, ← w, Category.assoc, hd]
  · intro hPushout
    let _ := hPushout
    let p := pushout.inl (adj.counit.app B) (F.map q)
    let i := pushout.inr (adj.counit.app B) (F.map q)
    have square : IsPushout (adj.counit.app B) (F.map q) p i :=
      IsPushout.of_hasPushout _ _
    refine ⟨_, p, ⟨adj.homEquiv I _ i, (compatible_iff adj q p i).mp square.w⟩, ?_⟩
    rintro X h ⟨k, hk⟩
    let j := (adj.homEquiv I X).symm k
    have hj : adj.counit.app B ≫ h = F.map q ≫ j :=
      (compatible_iff adj q h j).mpr (by simpa only [j, Equiv.apply_symm_apply] using hk)
    let d := square.desc h j hj
    have hd : p ≫ d = h := square.inl_desc h j hj
    refine ⟨d, hd, ?_⟩
    intro e he
    apply square.hom_ext (he.trans hd.symm)
    apply right_unique (h := h)
    · rw [← Category.assoc, ← square.w, Category.assoc, he]
    · rw [← Category.assoc, ← square.w, Category.assoc, hd]
