import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1
-- Credit: @heftystepon123-bit

namespace Erdos101DoubleCount

open EuclideanGeometry Finset
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

end Erdos101DoubleCount

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro S A hA hsum
  constructor
  · rw [← hsum]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  · intro p hpS
    let Ap := A.filter (fun L => p ∈ L)
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
    have hFcard : ∀ L ∈ Ap, (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hline := hA L hLA
      have hset : ((S.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) =
          (L : Set ℝ²) ∩ (S : Set ℝ²) := by
        ext x; simp [and_comm]
      have h4 : (S.filter (fun q => q ∈ L)).card = 4 := by
        have hnc := hline.2
        rw [← hset, Set.ncard_coe_finset] at hnc
        exact hnc
      have hpmem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpmem, h4]
    have hFdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hL1A, hpL1⟩ := Finset.mem_filter.mp hL1
      obtain ⟨hL2A, hpL2⟩ := Finset.mem_filter.mp hL2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have hqL1 : q ∈ L1 := (Finset.mem_filter.mp hq1').2
      have hqL2 : q ∈ L2 := (Finset.mem_filter.mp hq2').2
      obtain ⟨a1, _, b1, _, hab1, h1⟩ := (hA L1 hL1A).1
      obtain ⟨a2, _, b2, _, hab2, h2⟩ := (hA L2 hL2A).1
      have heq1 : affineSpan ℝ ({p, q} : Set ℝ²) = L1 := by
        rw [← h1] at hpL1 hqL1 ⊢
        exact Erdos101DoubleCount.affineSpan_pair_eq_of_mem hab1 (Ne.symm hqp) hpL1 hqL1
      have heq2 : affineSpan ℝ ({p, q} : Set ℝ²) = L2 := by
        rw [← h2] at hpL2 hqL2 ⊢
        exact Erdos101DoubleCount.affineSpan_pair_eq_of_mem hab2 (Ne.symm hqp) hpL2 hqL2
      exact hne (heq1.symm.trans heq2)
    have hFsub : Ap.biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
    have hbi := Finset.card_biUnion hFdisj
    have hsum3 : ∑ L ∈ Ap, (F L).card = 3 * Ap.card := by
      rw [Finset.sum_congr rfl hFcard, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : (Ap.biUnion F).card ≤ (S.erase p).card := Finset.card_le_card hFsub
    rw [hbi, hsum3, Finset.card_erase_of_mem hpS] at hle
    exact hle
