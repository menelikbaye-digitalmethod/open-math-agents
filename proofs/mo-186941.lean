import OMAStatements.S_mo_186941
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_186941
variable {K : Type*} [Category K] [MonoidalCategory K] {C A B D : K} [ComonObj C]
private theorem assocCup (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D) : cup (cup f g) h ≫ (α_ A B D).hom = cup f (cup g h) := by
  let δ : C ⟶ C ⊗ C := ComonObj.comul
  have L : (δ ≫ (f ⊗ₘ g)) ⊗ₘ h = (δ ▷ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have R : f ⊗ₘ (δ ≫ (g ⊗ₘ h)) = (C ◁ δ) ≫ (f ⊗ₘ (g ⊗ₘ h)) := by rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  change (δ ≫ ((δ ≫ (f ⊗ₘ g)) ⊗ₘ h)) ≫ _ = δ ≫ (f ⊗ₘ (δ ≫ (g ⊗ₘ h)))
  rw [L, R, Category.assoc, Category.assoc, associator_naturality]
  exact (ComonObj.comul_assoc_assoc C _).symm
private theorem pairCap (f : C ⟶ A) (g : C ⟶ B) : cap f ≫ A ◁ g = cup f g := by
  simp only [cap, cup, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
theorem OMA.solution : type_of% @OMA.S_mo_186941.main := by
  intro K _ _ _ C A B D _ _ f g h
  refine ⟨assocCup f g h, ?_, ?_, pairCap f g, ?_⟩
  · simp only [cup, Category.assoc, BraidedCategory.braiding_naturality, IsCommComonObj.comul_comm_assoc]
  · exact (assocCup f g (𝟙 C)).trans (pairCap f (cap g)).symm
  · simp [cap, cup, ← Category.assoc, ComonObj.counit_comul]
