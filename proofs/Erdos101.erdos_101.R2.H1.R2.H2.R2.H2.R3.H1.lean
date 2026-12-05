import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R3
-- Credit: @Oceanswave

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H1 := by
  classical
  intro S
  let bad : Finset ℝ := (S ×ˢ S).image (fun v => (v.2 0 - v.1 0) / (v.1 1 - v.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => hpq ?_⟩
  have h1 : p 1 = q 1 := by
    by_contra hne
    have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hne
    have hteq : (q 0 - p 0) / (p 1 - q 1) = t := by
      rw [div_eq_iff hsub]
      linarith
    apply ht
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hteq⟩
  have h0 : p 0 = q 0 := by
    rw [h1] at heq
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
