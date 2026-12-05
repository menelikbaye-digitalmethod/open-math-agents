import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3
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

theorem through_le (T : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²))
    (h : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (b : ℝ²)
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => b ∈ L] :
    (L4.filter (fun L => b ∈ L)).card ≤ T.card := by
  classical
  refine le_trans (Finset.card_le_card (t := T.image (fun q => line[ℝ, b, q])) ?_)
    Finset.card_image_le
  intro L hL
  rw [Finset.mem_filter] at hL
  have h4 := four_pts (hL := h L hL.1)
  have hne : ((T.filter (fun p => p ∈ L)).erase b).Nonempty := by
    rw [← Finset.card_pos]
    have h5 := Finset.pred_card_le_card_erase (a := b) (s := T.filter (fun p => p ∈ L))
    omega
  obtain ⟨q, hq⟩ := hne
  rw [Finset.mem_erase, Finset.mem_filter] at hq
  exact Finset.mem_image.mpr ⟨q, hq.2.1, line_thru (h L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)⟩

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro T B L4 h
  classical
  refine le_trans (Finset.card_le_card
    (t := B.biUnion (fun b => L4.filter (fun L => b ∈ L))) ?_) ?_
  · intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hL4, b, hb, hbL⟩ := hL
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hL4, hbL⟩⟩
  · refine le_trans Finset.card_biUnion_le ?_
    refine le_trans (Finset.sum_le_sum (fun b _ => OMA.Fable.through_le T L4 h b)) ?_
    rw [Finset.sum_const, smul_eq_mul]
