import OMAStatements.S_mo_415040
import Mathlib

open CategoryTheory Limits

universe v' u'

theorem OMA.mo415040_pb {C : Type u'} [Category.{v'} C] [Abelian C] {M : C} (S T : Subobject M) :
    IsPullback (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right)
      (Subobject.ofLE S (S ⊔ T) le_sup_left) (Subobject.ofLE T (S ⊔ T) le_sup_right) := by
  have s := Subobject.inf_isPullback S T
  have t' : IsPullback (𝟙 (S : C)) (Subobject.ofLE S (S ⊔ T) le_sup_left) S.arrow (S ⊔ T).arrow :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  refine IsPullback.of_right (h₁₂ := 𝟙 (S : C)) (h₂₂ := (S ⊔ T).arrow) ?_ ?_ t'
  · simpa using s
  · simp

theorem OMA.mo415040_iso {C : Type u'} [Category.{v'} C] [Abelian C] {M P : C} (S T : Subobject M)
    (i : (S : C) ⟶ P) (j : (T : C) ⟶ P) (k : P ⟶ ((S ⊔ T : Subobject M) : C)) [Mono k]
    (hi : i ≫ k = Subobject.ofLE S (S ⊔ T) le_sup_left)
    (hj : j ≫ k = Subobject.ofLE T (S ⊔ T) le_sup_right) : IsIso k := by
  have hSU : S ≤ Subobject.mk (k ≫ (S ⊔ T).arrow) :=
    Subobject.le_mk_of_comm i (by rw [← Category.assoc, hi, Subobject.ofLE_arrow])
  have hTU : T ≤ Subobject.mk (k ≫ (S ⊔ T).arrow) :=
    Subobject.le_mk_of_comm j (by rw [← Category.assoc, hj, Subobject.ofLE_arrow])
  have hUle : Subobject.mk (k ≫ (S ⊔ T).arrow) ≤ S ⊔ T := Subobject.mk_le_of_comm k rfl
  have hU : Subobject.mk (k ≫ (S ⊔ T).arrow) = S ⊔ T := le_antisymm hUle (sup_le hSU hTU)
  have hk : k = (Subobject.underlyingIso (k ≫ (S ⊔ T).arrow)).inv ≫
      Subobject.ofLE (Subobject.mk (k ≫ (S ⊔ T).arrow)) (S ⊔ T) hUle := by
    rw [← cancel_mono (S ⊔ T).arrow, Category.assoc, Subobject.ofLE_arrow,
      Subobject.underlyingIso_arrow]
  have : IsIso (Subobject.ofLE (Subobject.mk (k ≫ (S ⊔ T).arrow)) (S ⊔ T) hUle) :=
    ⟨⟨Subobject.ofLE (S ⊔ T) (Subobject.mk (k ≫ (S ⊔ T).arrow)) hU.ge, by simp, by simp⟩⟩
  rw [hk]
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_415040.main := by
  intro C _ _ M S T
  have h₂ := OMA.mo415040_pb S T
  have h₁ := IsPushout.of_hasPushout (Subobject.ofLE (S ⊓ T) S inf_le_left)
    (Subobject.ofLE (S ⊓ T) T inf_le_right)
  have hk : Mono (pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) :
        pushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right) ⟶
          ((S ⊔ T : Subobject M) : C)) :=
    h₁.mono_of_isPullback_of_mono h₂ _ (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  refine ⟨hk, ?_⟩
  have hiso : IsIso (pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) :
        pushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right) ⟶
          ((S ⊔ T : Subobject M) : C)) :=
    OMA.mo415040_iso S T (pushout.inl _ _) (pushout.inr _ _) _ (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _)
  refine IsPushout.of_iso h₁ (Iso.refl _) (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ _ hiso)
    ?_ ?_ ?_ ?_
  · simp
  · simp
  · simpa using pushout.inl_desc _ _ _
  · simpa using pushout.inr_desc _ _ _
