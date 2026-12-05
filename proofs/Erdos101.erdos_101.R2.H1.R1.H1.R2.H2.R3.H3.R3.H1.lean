import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3

namespace OMA.S101fp

open EuclideanGeometry Finset

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end OMA.S101fp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3.H1 := by
  classical
  intro S _ T' hT e he
  convert OMA.S101fp.four_points (hT e he) using 2
