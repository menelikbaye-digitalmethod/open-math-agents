import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R2
-- Credit: @theopavlove
-- H3 := ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),     (∀ e ∈ T', (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →     ∀ e ∈ T', ((e.2.2 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =       ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0)

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H3 := by
  intro S T' h e he
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h e he)
  rw [← ht]
  have h1 : (AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) t) 1
      = (e.1 : ℝ²) 1 + t * ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) := by
    simp [AffineMap.lineMap_apply_module]
    ring
  have h0 : (AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) t) 0
      = (e.1 : ℝ²) 0 + t * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) := by
    simp [AffineMap.lineMap_apply_module]
    ring
  rw [h1, h0]
  ring
