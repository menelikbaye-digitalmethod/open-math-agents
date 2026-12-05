import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro X Y Z B hB
  choose! x hx y hy z hz hxy hzx hzy hline hzL using hB
  refine Finset.card_le_card_of_injOn (fun L => (x L, y L, z L)) ?_ ?_
  · intro L hL
    have hL0 : L ∈ B := hL
    have hmem : z L ∈ line[ℝ, x L, y L] := by
      have h0 : z L ∈ L := hzL L hL0
      exact (congrArg (fun S => z L ∈ S) (hline L hL0)).mpr h0
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨hx L hL0, hy L hL0, hz L hL0⟩, hxy L hL0, hzx L hL0, hzy L hL0, hmem⟩
  · intro L hL L' hL' h
    have hL0 : L ∈ B := hL
    have hL0' : L' ∈ B := hL'
    simp only [Prod.mk.injEq] at h
    rw [← hline L hL0, ← hline L' hL0', h.1, h.2.1]
