import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3

-- Shorter proof (the first solve keeps its credit, @DPS0340): every counted line passes through some b in B
-- and a second point x of T, so it is line[b, x]; there are at most |B| * |T| such lines.

open EuclideanGeometry Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H1 := by
  intro T B L4 hL4
  calc _ ≤ ((B ×ˢ T).image fun e => line[ℝ, e.1, e.2]).card := card_le_card fun L hL => by
        obtain ⟨hL, a, ha, onL⟩ := mem_filter.mp hL
        have h := hL4 L hL
        dsimp only [linesWithPointsFor] at h
        obtain ⟨⟨p, hp, q, hq, pq, rfl⟩, -⟩ := h
        obtain ⟨x, hx, ne, hx'⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
          by_cases ap : a = p
          · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
          · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
        exact mem_image.2 ⟨(a, x), mem_product.2 ⟨ha, hx⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne onL hx' ne⟩
    _ ≤ _ := card_image_le.trans (card_product B T).le
