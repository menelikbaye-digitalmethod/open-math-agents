import OMAStatements.S_mo_173664
import Mathlib

universe v u

open CategoryTheory CategoryTheory.Limits

theorem OMA.modularAux {C : Type u} [Category.{v} C] [Abelian C] {X : C}
    (A B D : Subobject X) (hAD : A ≤ D) :
    (B ⊔ A) ⊓ D ≤ (B ⊓ D) ⊔ A := by
  have hsup : B ⊔ A = imageSubobject (biprod.desc B.arrow A.arrow) := by
    apply le_antisymm
    · apply sup_le
      · exact Subobject.le_of_comm (biprod.inl ≫ factorThruImageSubobject _) (by simp [imageSubobject_arrow_comp])
      · exact Subobject.le_of_comm (biprod.inr ≫ factorThruImageSubobject _) (by simp [imageSubobject_arrow_comp])
    · exact imageSubobject_le _ (biprod.desc (Subobject.ofLE _ _ le_sup_left)
        (Subobject.ofLE _ _ le_sup_right)) (by ext <;> simp)
  have h1 : (B ⊔ A) ⊓ D ≤ imageSubobject (biprod.desc B.arrow A.arrow) := hsup ▸ inf_le_left
  obtain ⟨P, π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi
    (factorThruImageSubobject (biprod.desc B.arrow A.arrow)) (Subobject.ofLE _ _ h1)
  have key : π ≫ ((B ⊔ A) ⊓ D).arrow =
      (x ≫ biprod.fst) ≫ B.arrow + (x ≫ biprod.snd) ≫ A.arrow := by
    rw [← Subobject.ofLE_arrow h1, ← Category.assoc, hx, Category.assoc,
      imageSubobject_arrow_comp, biprod.desc_eq]
    simp [Preadditive.comp_add]
  have hD : D.Factors ((x ≫ biprod.fst) ≫ B.arrow) := by
    apply Subobject.factors_left_of_factors_add _ ((x ≫ biprod.snd) ≫ A.arrow)
    · rw [← key]
      exact Subobject.factors_of_le _ inf_le_right (Subobject.factors_comp_arrow _)
    · exact Subobject.factors_of_le _ hAD (Subobject.factors_comp_arrow _)
  have hT : ((B ⊓ D) ⊔ A).Factors (π ≫ ((B ⊔ A) ⊓ D).arrow) := by
    rw [key]
    apply Subobject.factors_add
    · apply Subobject.sup_factors_of_factors_left
      rw [Subobject.inf_factors]
      exact ⟨Subobject.factors_comp_arrow _, hD⟩
    · apply Subobject.sup_factors_of_factors_right
      exact Subobject.factors_comp_arrow _
  have hzero : ((B ⊔ A) ⊓ D).arrow ≫ cokernel.π ((B ⊓ D) ⊔ A).arrow = 0 := by
    rw [← cancel_epi π, ← Category.assoc, ← Subobject.factorThru_arrow _ _ hT, Category.assoc,
      cokernel.condition, comp_zero, comp_zero]
  exact Subobject.le_of_comm (Abelian.monoLift _ _ hzero) (Abelian.monoLift_comp _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_173664.main := by
  intro C _ _ X M' M N' N hM hN
  apply le_antisymm
  · exact OMA.modularAux (M ⊓ N') M' N (le_trans inf_le_right hN)
  · apply sup_le
    · exact le_inf (le_trans inf_le_left le_sup_left) inf_le_right
    · exact le_inf le_sup_right (le_trans inf_le_right hN)
