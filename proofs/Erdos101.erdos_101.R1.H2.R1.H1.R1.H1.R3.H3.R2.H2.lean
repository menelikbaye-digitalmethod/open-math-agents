import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_line_eq {a b x y : ℝ²} (hab : a ≠ b) (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b])
    (hxy : x ≠ y) : line[ℝ, x, y] = line[ℝ, a, b] := by
  have hle : line[ℝ, x, y] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hx hy
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · have hd := AffineSubspace.direction_le hle
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd ⊢
    apply Submodule.eq_of_le_of_finrank_eq hd
    rw [finrank_span_singleton (vsub_ne_zero.mpr hxy), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨x, mem_affineSpan ℝ (Set.mem_insert x _)⟩

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H2
  intro S T' hT t ht
  obtain ⟨h1, h2, hc⟩ := hT t ht
  have hne12 : (t.1 : ℝ²) ≠ (t.2.1 : ℝ²) := fun h => h1 (by rw [h])
  have hne13 : (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) := fun h => h2 (by rw [h])
  have hmem : (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne12
  refine ⟨hmem, ?_⟩
  have hx : (t.1 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] := left_mem_affineSpan_pair ℝ _ _
  exact (od_line_eq hne12 hx hmem hne13).symm

end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H2 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H2.leaf
