import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3_H3_R2.H2 := by
  intro S
  refine Set.Finite.subset ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) ?_
  intro L hL
  obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := hL
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
