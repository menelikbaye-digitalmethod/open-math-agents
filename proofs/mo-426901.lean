import OMAStatements.S_mo_426901
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hP
  let p1 : A ⨿ B ⟶ A := coprod.desc (𝟙 A) 0
  let p2 : A ⨿ B ⟶ B := coprod.desc 0 (𝟙 B)
  have hid : p1 ≫ coprod.inl + p2 ≫ coprod.inr = 𝟙 (A ⨿ B) := by
    apply coprod.hom_ext <;> simp only [Preadditive.comp_add, p1, p2, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc, coprod.inl_desc, coprod.inr_desc, Category.id_comp, Category.comp_id,
      zero_comp, comp_zero, add_zero, zero_add]
  have hdesc : coprod.desc i j = p1 ≫ i + p2 ≫ j := by
    apply coprod.hom_ext <;> simp only [Preadditive.comp_add, p1, p2, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc, coprod.inl_desc, coprod.inr_desc, Category.id_comp, Category.comp_id,
      zero_comp, comp_zero, add_zero, zero_add]
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  rw [hdesc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at hg
  have hcond : (g ≫ p1) ≫ i = (-(g ≫ p2)) ≫ j := by
    rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left hg
  let l : Z ⟶ pullback i j := pullback.lift (g ≫ p1) (-(g ≫ p2)) hcond
  have hf : (pullback.fst i j : pullback i j ⟶ A) = 0 := hP.hom_ext _ _
  have hs : (pullback.snd i j : pullback i j ⟶ B) = 0 := hP.hom_ext _ _
  have h1 : g ≫ p1 = 0 := by
    have := pullback.lift_fst (g ≫ p1) (-(g ≫ p2)) hcond
    rw [hf, comp_zero] at this; exact this.symm
  have h2 : g ≫ p2 = 0 := by
    have := pullback.lift_snd (g ≫ p1) (-(g ≫ p2)) hcond
    rw [hs, comp_zero] at this; exact neg_eq_zero.mp this.symm
  calc g = g ≫ 𝟙 (A ⨿ B) := (Category.comp_id g).symm
    _ = g ≫ (p1 ≫ coprod.inl + p2 ≫ coprod.inr) := by rw [hid]
    _ = 0 := by
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h1, h2]; simp
