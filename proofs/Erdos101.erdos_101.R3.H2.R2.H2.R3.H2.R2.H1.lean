import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2.H1 := by
  intro T A hA
  classical
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (T.filter (fun p => p ∈ L)).offDiag
  have hcard : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    have h4 := OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (hA L hL)
    simp only [P, Finset.offDiag_card, h4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨_, hpL⟩, ⟨_, hqL⟩, hpq⟩ := h1
    obtain ⟨⟨_, hpL'⟩, ⟨_, hqL'⟩, _⟩ := h2
    apply hne
    obtain ⟨⟨x, _, y, _, _, rfl⟩, _⟩ := hA L hL
    obtain ⟨⟨x', _, y', _, _, rfl⟩, _⟩ := hA L' hL'
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL' hqL' hpq)
  have hsub : A.biUnion P ⊆ T.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, _, ⟨hp, _⟩, ⟨hq, _⟩, hne⟩ := hx
    exact ⟨hp, hq, hne⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at h1
  have h2 : T.card * T.card - T.card = T.card * (T.card - 1) := by rw [Nat.mul_sub_one]
  omega
-- Re-run after the statement or reduction merged upstream.
