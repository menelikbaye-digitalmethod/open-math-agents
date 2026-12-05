import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3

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

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3
  intro S T' hinj p
  have hinj' : Set.InjOn (fun t : S × S × S => t.2.1) ↑(T'.filter (fun t => t.1 = p)) := by
    intro t ht t' ht' h
    have hts := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    have hts' := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    apply hinj (Finset.mem_coe.mpr hts.1) (Finset.mem_coe.mpr hts'.1)
    simp only at h ⊢
    rw [hts.2, hts'.2, h]
  calc (T'.filter (fun t => t.1 = p)).card ≤ (Finset.univ : Finset S).card := by
        first
          | exact Finset.card_le_card_of_injOn (fun t => t.2.1) (fun t _ => Finset.mem_univ _) hinj'
          | exact Finset.card_le_card_of_injOn (fun t => t.2.1) (fun t _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj'
    _ = S.card := by simp

end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3.leaf
