import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib

/-!
# Proved Hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R1.H1.R2.H2.R3`
-/

-- Credit: @DPS0340

namespace Scratch101R1H1R2H2R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem h1_four_part_saturation :
    ∀ (S W0 W1 W2 W3 : Finset ℝ²),
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by
  intro S W0 W1 W2 W3 h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 B hB L hL x hxS hxL
  obtain ⟨hfour, c0, c1, c2, c3⟩ := hB L hL
  set F0 := W0.filter (fun p => p ∈ L)
  set F1 := W1.filter (fun p => p ∈ L)
  set F2 := W2.filter (fun p => p ∈ L)
  set F3 := W3.filter (fun p => p ∈ L)
  set FS := S.filter (fun p => p ∈ L)
  have f01 : Disjoint F0 F1 := hd01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have f02 : Disjoint F0 F2 := hd02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have f03 : Disjoint F0 F3 := hd03.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have f12 : Disjoint F1 F2 := hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have f13 : Disjoint F1 F3 := hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have f23 : Disjoint F2 F3 := hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard4 : (F0 ∪ F1 ∪ F2 ∪ F3).card = 4 := by
    have u1 : (F0 ∪ F1).card = 2 := by
      rw [Finset.card_union_of_disjoint f01, c0, c1]
    have u2 : (F0 ∪ F1 ∪ F2).card = 3 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨f02, f12⟩), u1, c2]
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨f03, f13⟩, f23⟩), u2, c3]
  have hsubFS : F0 ∪ F1 ∪ F2 ∪ F3 ⊆ FS := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp012 | hp3
    · rcases Finset.mem_union.mp hp012 with hp01 | hp2
      · rcases Finset.mem_union.mp hp01 with hp0 | hp1
        · exact Finset.mem_filter.mpr ⟨h0 (Finset.mem_filter.mp hp0).1, (Finset.mem_filter.mp hp0).2⟩
        · exact Finset.mem_filter.mpr ⟨h1 (Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp1).2⟩
      · exact Finset.mem_filter.mpr ⟨h2 (Finset.mem_filter.mp hp2).1, (Finset.mem_filter.mp hp2).2⟩
    · exact Finset.mem_filter.mpr ⟨h3 (Finset.mem_filter.mp hp3).1, (Finset.mem_filter.mp hp3).2⟩
  have hFS_card : FS.card = 4 := by
    have hncard := hfour.2
    have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = (FS : Set ℝ²) := by
      ext p
      simp only [Set.mem_inter_iff, SetLike.mem_coe, FS, Finset.mem_filter, and_comm]
    rw [hset, Set.ncard_coe_finset] at hncard
    exact hncard
  have heq : F0 ∪ F1 ∪ F2 ∪ F3 = FS :=
    Finset.eq_of_subset_of_card_le hsubFS (by rw [hFS_card, hcard4])
  have hxU : x ∈ F0 ∪ F1 ∪ F2 ∪ F3 := heq ▸ Finset.mem_filter.mpr ⟨hxS, hxL⟩
  rcases Finset.mem_union.mp hxU with hx012 | hx3
  · rcases Finset.mem_union.mp hx012 with hx01 | hx2
    · rcases Finset.mem_union.mp hx01 with hx0 | hx1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hx0).1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hx1).1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hx2).1)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mp hx3).1

end Scratch101R1H1R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H1 := Scratch101R1H1R2H2R3.h1_four_part_saturation
