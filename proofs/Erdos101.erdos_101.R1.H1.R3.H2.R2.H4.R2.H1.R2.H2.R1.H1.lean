import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1
import Mathlib

/-! The points of `W` on the line through `q` and `a` (with `q ∉ W`) form, together with `q`,
a collinear subset of `S`. If there were four of them, adding `q` would give five collinear
points of `S`, contradicting `NonCollinearFor 5`. -/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1.H1 := by
  classical
  intro S W q hWS hqS hqW hnc _ a ha
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨B, hBF, hBc⟩ := Finset.exists_subset_card_eq (n := 4) hlt
  have hBW : B ⊆ W := fun x hx => (Finset.mem_filter.mp (hBF hx)).1
  have hqB : q ∉ B := fun h => hqW (hBW h)
  have hsub : ((insert q B : Finset ℝ²) : Set ℝ²) ⊆ (line[ℝ,q,a] : Set ℝ²) := by
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact left_mem_affineSpan_pair ℝ _ _
    · have hxF := (Finset.mem_filter.mp (hBF (Finset.mem_coe.mp hx))).2
      rw [hxF]
      exact right_mem_affineSpan_pair ℝ _ _
  have hcol : Collinear ℝ ((insert q B : Finset ℝ²) : Set ℝ²) := by
    have h2 := collinear_pair ℝ q a
    unfold Collinear at h2 ⊢
    have hle := vectorSpan_mono ℝ hsub
    rw [← AffineSubspace.direction, direction_affineSpan] at hle
    exact (Submodule.rank_mono hle).trans h2
  refine hnc _ ?_ (Finset.finite_toSet _) ?_ hcol
  · intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact hqS
    · exact hWS (hBW (Finset.mem_coe.mp hx))
  · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hqB, hBc]
