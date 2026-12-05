import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

/-! A three-point set with fewer than three distances has an isosceles vertex. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H1 := by
  classical
  intro X _ S hcard hbound
  rw [hcard] at hbound
  change (distanceSet S).card < 3 at hbound
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := card_eq_three.mp hcard
  have ⟨ha, hb, hc⟩ : a ∈ S ∧ b ∈ S ∧ c ∈ S := by simp [hS]
  by_cases h₁ : dist a b = dist a c
  · exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h₁⟩
  by_cases h₂ : dist a b = dist b c
  · exact ⟨b, hb, a, ha, c, hc, hab.symm, hbc, hac, (dist_comm b a).trans h₂⟩
  by_cases h₃ : dist a c = dist b c
  · exact ⟨c, hc, a, ha, b, hb, hac.symm, hbc.symm, hab,
      (dist_comm c a).trans (h₃.trans (dist_comm b c))⟩
  have edge_mem (x y : X) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      dist x y ∈ distanceSet S :=
    mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hsub : {dist a b, dist a c, dist b c} ⊆ distanceSet S := by
    simp [insert_subset_iff, edge_mem a b ha hb hab, edge_mem a c ha hc hac,
      edge_mem b c hb hc hbc]
  have hcardle := card_le_card hsub
  simp [h₁, h₂, h₃] at hcardle
  omega
