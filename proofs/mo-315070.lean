import OMAStatements.S_mo_315070
import Mathlib
open OMA.S_mo_315070
noncomputable section
private def augmentation (X : Type) : C₀ X →+ ℤ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

private theorem aug_boundary (X : Type) [TopologicalSpace X] (b : C₁ X) :
    augmentation X (boundary X b) = 0 := by
  induction b using Finsupp.induction with
  | zero => simp
  | single_add p n b hp hn ih =>
    rw [map_add, map_add, ih, add_zero, boundary, Finsupp.liftAddHom_apply_single]
    change augmentation X ((Finsupp.single (p 1) n) - Finsupp.single (p 0) n) = 0
    rw [map_sub]
    simp [augmentation]

private theorem cone_zero (X : Type) [TopologicalSpace X] (a : identityConeH₀ X) : a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H a =>
    apply (QuotientAddGroup.eq_zero_iff a).2
    exact ⟨(0, a), by simp [identityConeBoundary]⟩

theorem OMA.solution : type_of% @OMA.S_mo_315070.main := by
  rintro ⟨e⟩
  let a : C₀ unitInterval := Finsupp.single 0 1
  have hq : (QuotientAddGroup.mk' (boundary unitInterval).range) a = 0 := by
    apply e.injective
    rw [e.map_zero]
    exact cone_zero _ _
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff a).1 hq
  have h := aug_boundary unitInterval b
  rw [hb] at h
  have ha : augmentation unitInterval a = 1 := by
    simp [augmentation, a]
  omega
