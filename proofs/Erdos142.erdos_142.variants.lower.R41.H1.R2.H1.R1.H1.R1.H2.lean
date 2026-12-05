import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1_H1_R1.H2 := by
  intro N q hq c
  have hsum : ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun n => c n = t)).card = N := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N)
      (t := Finset.univ) (by intro x _; simp)]
    simp
  by_contra h
  push_neg at h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin q)))
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun t _ => h t)
  rw [← Finset.mul_sum, hsum] at hlt
  simp at hlt
