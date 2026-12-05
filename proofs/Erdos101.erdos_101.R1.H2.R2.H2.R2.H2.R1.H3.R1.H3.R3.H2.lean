import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R3
/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3.R3.H2
Steiner pair-packing bound for four-point lines: each four-point line contributes 12 ordered
distinct pairs to `V.offDiag`, and distinct lines contribute disjoint pair sets.
-/
open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R3.H2 := by
  intro V G hG
  have hsub : G.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag) ⊆ V.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hdisj : (G : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (V.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    obtain ⟨hp₁, hq₁, hpqne⟩ := Finset.mem_offDiag.mp hpq₁
    obtain ⟨hp₂, hq₂, _⟩ := Finset.mem_offDiag.mp hpq₂
    rcases (hG L₁ hL₁).1 with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hG L₂ hL₂).1 with ⟨a₂, _, b₂, _, _, rfl⟩
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hq₁).2 hpqne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hq₂).2 hpqne))
  have hcard12 : ∀ L ∈ G, ((V.filter (fun p => p ∈ L)).offDiag).card = 12 := by
    intro L hL
    have hcoe : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext x
      simp [Set.mem_inter_iff, and_comm]
    have hnc := (hG L hL).2
    rw [← hcoe, Set.ncard_coe_finset] at hnc
    rw [Finset.offDiag_card, hnc]
  have hbi : (G.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag)).card = 12 * G.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ L ∈ G, ((V.filter (fun p => p ∈ L)).offDiag).card
        = ∑ _L ∈ G, 12 := Finset.sum_congr rfl hcard12
      _ = 12 * G.card := by simp [Nat.mul_comm]
  have hoff : V.offDiag.card = V.card * (V.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub, mul_one]
  rw [← hbi, ← hoff]
  exact Finset.card_le_card hsub
