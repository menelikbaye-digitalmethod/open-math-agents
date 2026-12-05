import OMAStatements.S_mo_188171
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_188171.main := by
  intro Y Z G D W s t hs ht hc j hj f i hi dense a h₁ h₂
  let g := prod.lift s t
  let d := prod.lift j f
  have h : i ≫ d = a ≫ g := by
    apply prod.hom_ext <;> simp [d,g,h₁,h₂]
  let e := pullback.fst d g
  let b := pullback.snd d g
  haveI : IsIso e := dense _ e ⟨pullback.lift i a h, pullback.lift_fst _ _ _⟩
  have H : e ≫ d = b ≫ g := pullback.condition
  have Hs : e ≫ j = b ≫ s := by simpa only [d,g,Category.assoc,prod.lift_fst] using congrArg (fun v => v ≫ prod.fst) H
  have Ht : e ≫ f = b ≫ t := by simpa only [d,g,Category.assoc,prod.lift_snd] using congrArg (fun v => v ≫ prod.snd) H
  haveI : IsOpenImmersion (b ≫ s) := Hs ▸ IsOpenImmersion.comp e j
  haveI : IsOpenImmersion b := IsOpenImmersion.of_comp b s
  have eq : f = inv e ≫ b ≫ t := by rw [← Ht]; simp
  rw [eq]
  infer_instance
