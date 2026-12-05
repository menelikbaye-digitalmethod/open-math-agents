import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem pencil {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²}
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => p ∈ L] (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hT : ∀ L ∈ A.filter (fun L => p ∈ L), (T L).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    have hm : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hL.2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hm, four_pts (hA L hL.1)]
  have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L),
      L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.mem_filter] at hL hL'
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq hq'
    exact hne ((line_thru (hA L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)).symm.trans
      (line_thru (hA L' hL'.1) hL'.2 hq'.2.2 (Ne.symm hq'.1)))
  have hsub : (A.filter (fun L => p ∈ L)).biUnion T ⊆ S.erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨L, _, hq⟩ := hq
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at hcard
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro S A hA
  classical
  refine ⟨?_, fun p hp => OMA.Fable.pencil hA hp⟩
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := A)
    (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 :=
    fun L hL => OMA.Fable.four_pts (hA L hL)
  rw [h, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
