import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R3.H1 (shorter proof; original by @stoyanov-x)

open EuclideanGeometry

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H1 := by
  have c : ∀ (P : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), (∀ L ∈ B, ∃ p ∈ P, p ∈ L) →
      B.card ≤ ∑ p ∈ P, (B.filter (p ∈ ·)).card := fun P B h =>
    (Finset.card_le_card fun L hL => by
      obtain ⟨p, hp, h'⟩ := h L hL
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hL, h'⟩⟩).trans Finset.card_biUnion_le
  intro X Y Z B h
  refine ⟨c _ _ fun L hL => ?_, c _ _ fun L hL => ?_, c _ _ fun L hL => ?_⟩ <;>
    obtain ⟨x, hx, y, hy, z, hz, -, -, -, rfl, h'⟩ := h L hL
  exacts [⟨x, hx, left_mem_affineSpan_pair ℝ x y⟩, ⟨y, hy, right_mem_affineSpan_pair ℝ x y⟩, ⟨z, hz, h'⟩]
