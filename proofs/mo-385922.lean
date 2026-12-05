import OMAStatements.S_mo_385922
import Mathlib
open OMA.S_mo_385922

theorem OMA.solution : type_of% @OMA.S_mo_385922.main := by
  classical
  constructor
  · let d : Set Bool → Set Bool := fun A => A ∪ Bool.not ⁻¹' A
    refine ⟨id, d, ⟨fun _ => Set.Subset.rfl, monotone_id, fun _ => rfl⟩, ⟨fun _ => Set.subset_union_left, ?_, ?_⟩, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro A B h x hx
      exact hx.elim (fun ha => Or.inl (h ha)) (fun ha => Or.inr (h ha))
    · intro A
      ext x
      change ((x ∈ A ∨ (!x) ∈ A) ∨ ((!x) ∈ A ∨ (!(!x)) ∈ A)) ↔ _
      change _ ↔ x ∈ A ∨ (!x) ∈ A
      simp only [Bool.not_not]
      tauto
    · intro h
      have he := congrFun h ({true} : Set Bool)
      have hx : false ∈ d {true} := Or.inr (by simp)
      rw [← he] at hx
      exact (by simp : false ∉ ({true} : Set Bool)) hx
    · intro A h
      simp [d, h]
  · intro C hc hn
    by_cases hu : () ∈ C Unit ∅
    · right
      intro α A
      apply Set.eq_univ_of_forall
      intro x
      have h := hn Unit α (fun _ => x) A
      have hm := (hc Unit).2.1 (Set.empty_subset ((fun _ : Unit => x) ⁻¹' A)) hu
      rw [h] at hm
      exact hm
    · left
      intro α A
      apply Set.Subset.antisymm _ ((hc α).1 A)
      intro x hx
      by_contra ha
      have hp : (fun _ : Unit => x) ⁻¹' A = ∅ := by ext; simp [ha]
      have h := hn Unit α (fun _ => x) A
      rw [hp] at h
      apply hu
      rw [h]
      exact hx
