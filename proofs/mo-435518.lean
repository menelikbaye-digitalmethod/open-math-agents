import OMAStatements.S_mo_435518
import Mathlib
open CategoryTheory MonoidalCategory Opposite
open scoped MonoidalCategory BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435518.main := by
  intro C _ _ _ _ V W c a b d t E _ _ I h k f v w n s p q expand
  simp_rw [I.slideL]
  rw [I.slideR]
  let L : (c ⟶ a ⊗ d) →ₗ[ℂ] E :=
    (LinearMap.applyₗ w).comp ((LinearMap.applyₗ v).comp I.insert)
  change (∑ i, L _) = L _
  rw [← map_sum]
  apply congrArg L
  simp_rw [comp_whiskerRight, ← Category.assoc]
  rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, expand]
  simp only [Category.assoc, whiskerLeft_comp]
  congr 1
  congr 1
  rw [← Category.assoc, ← associator_inv_naturality_middle, Category.assoc]
  congr 1
  rw [← triangle, Iso.inv_hom_id_assoc]
