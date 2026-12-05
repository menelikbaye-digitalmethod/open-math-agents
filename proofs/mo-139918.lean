import OMAStatements.S_mo_139918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  intro X _ R S B hrefl hsymm hS hB hcard
  classical
  have hmem : ∀ x z : X, z ∈ OMA.S_mo_139918.forbidden R x ↔ R x z := by
    intro x z
    unfold OMA.S_mo_139918.forbidden
    simp
  have hex : ∃ z : X, ∀ x ∈ S, ¬ R x z := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset X) ⊆ S.biUnion (OMA.S_mo_139918.forbidden R) := by
      intro z _
      obtain ⟨x, hx, hxz⟩ := hcon z
      exact Finset.mem_biUnion.mpr ⟨x, hx, (hmem x z).mpr hxz⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := S) (t := OMA.S_mo_139918.forbidden R)
    have h3 : ∑ x ∈ S, (OMA.S_mo_139918.forbidden R x).card ≤ S.card * B := by
      have := Finset.sum_le_sum hB
      simpa [Finset.sum_const, smul_eq_mul] using this
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨z, hz⟩ := hex
  have hzS : z ∉ S := fun h => hz z h (hrefl z)
  refine ⟨insert z S, Finset.subset_insert _ _, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact fun h => hz b hb (hsymm _ _ h)
    · exact hz a ha
    · exact hS a ha b hb hab
  · rw [Finset.card_insert_of_notMem hzS]
    omega
