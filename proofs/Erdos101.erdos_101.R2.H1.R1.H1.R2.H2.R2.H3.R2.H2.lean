import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R2
-- Credit: @matheusjunior

open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2.H2 := by
  intro S S1 S2 S3 T' hinj hmem p
  constructor
  · refine card_le_card_of_injOn (fun e => (e.2.1 : ℝ²)) (fun e he => ?_) (fun e he e' he' h => ?_)
    · exact (hmem e (mem_filter.mp he).1).2.1
    · obtain ⟨heT, he1⟩ := mem_filter.mp he
      obtain ⟨he'T, he'1⟩ := mem_filter.mp he'
      apply hinj heT he'T
      dsimp only at h ⊢
      rw [he1, he'1, h]
  · refine card_le_card_of_injOn (fun e => (e.1 : ℝ²)) (fun e he => ?_) (fun e he e' he' h => ?_)
    · exact (hmem e (mem_filter.mp he).1).1
    · obtain ⟨heT, he2⟩ := mem_filter.mp he
      obtain ⟨he'T, he'2⟩ := mem_filter.mp he'
      apply hinj heT he'T
      dsimp only at h ⊢
      rw [h, he2, he'2]
