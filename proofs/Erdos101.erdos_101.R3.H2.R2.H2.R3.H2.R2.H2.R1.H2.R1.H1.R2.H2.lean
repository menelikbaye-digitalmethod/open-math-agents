import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @ProprietorIvan
-- H2 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧     (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro S A hA
  have hcard : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨_, hn⟩ := hA L hL
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (↑L ∩ ↑S) := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hn
  have hline : ∀ L ∈ A, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → line[ℝ, p, q] = L := by
    intro L hL p q hp hq hpq
    obtain ⟨hdet, _⟩ := hA L hL
    obtain ⟨a, _, b, _, _, rfl⟩ := hdet
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  refine ⟨?_, ?_⟩
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ S, ∑ L ∈ A, (if p ∈ L then 1 else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ L ∈ A, ∑ p ∈ S, (if p ∈ L then 1 else 0) := Finset.sum_comm
      _ = ∑ _L ∈ A, 4 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [← Finset.card_filter]
          exact hcard L hL
      _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun q => q ∈ L)).erase p) := by
      intro L hL L' hL' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_erase, Finset.mem_filter] at h1 h2
      have hL1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      have hL2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL')
      exact hne ((hline L hL1.1 p x hL1.2 h1.2.2 (Ne.symm h1.1)).symm.trans
        (hline L' hL2.1 p x hL2.2 h2.2.2 (Ne.symm h2.1)))
    have hsub : (A.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun q => q ∈ L)).erase p) ⊆ S.erase p := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hx ⊢
      obtain ⟨L, _, h1, h2, _⟩ := hx
      exact ⟨h1, h2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at h1
    have h2 : ∑ L ∈ A.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card =
        ∑ _L ∈ A.filter (fun L => p ∈ L), 3 := by
      refine Finset.sum_congr rfl fun L hL => ?_
      have hL' := Finset.mem_filter.mp hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL'.2⟩), hcard L hL'.1]
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    calc 3 * (A.filter (fun L => p ∈ L)).card = (A.filter (fun L => p ∈ L)).card * 3 := mul_comm _ _
      _ ≤ S.card - 1 := h1

