import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3
import Mathlib
namespace OMAProof84103H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3.H1 := by
  intro S _ A hA p hp
  set F := A.filter (fun L => p ∈ L) with hF
  have hcard : ∀ L ∈ F, ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
    intro L hL
    have hL' := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL'.2⟩), l4_four (hA L hL'.1)]
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' →
      Disjoint ((S.filter (fun x => x ∈ L)).erase p) ((S.filter (fun x => x ∈ L')).erase p) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_erase, Finset.mem_filter] at hq hq'
    have h1 := Finset.mem_filter.mp hL
    have h2 := Finset.mem_filter.mp hL'
    apply hne
    rw [← line_eq_of_two (hA L h1.1) h1.2 hq.2.2 (Ne.symm hq.1),
      line_eq_of_two (hA L' h2.1) h2.2 hq'.2.2 (Ne.symm hq'.1)]
  have hsub : F.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
    intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hq
    obtain ⟨L, -, hne, hqS, -⟩ := hq
    exact Finset.mem_erase.mpr ⟨hne, hqS⟩
  have h3 : (F.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p)).card = F.card * 3 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp, h3] at h4
  have : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

end OMAProof84103H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3.H1 := OMAProof84103H1.main
