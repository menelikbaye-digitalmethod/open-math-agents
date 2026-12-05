import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by
  intro S
  refine ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      affineSpan ℝ {pq.1, pq.2})).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩
