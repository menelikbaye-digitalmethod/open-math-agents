import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3
  intro S T' hT t ht
  obtain ⟨_, hcol⟩ := hT t ht
  rw [collinear_iff_of_mem (p₀ := (t.1 : ℝ²)) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hb⟩ := hv (t.2.1 : ℝ²) (by simp)
  obtain ⟨rc, hc⟩ := hv (t.2.2 : ℝ²) (by simp)
  rw [hb, hc]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3.leaf
