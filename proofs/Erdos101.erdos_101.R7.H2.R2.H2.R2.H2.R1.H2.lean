import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1.H2 := by
  intro α S c K m _ h
  by_contra hne
  push_neg at hne
  have hlt : K * ∑ a ∈ S, (S.filter (fun b => c b = c a)).card < S.card * m := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ S, K * (S.filter (fun b => c b = c a)).card < ∑ _a ∈ S, m :=
          Finset.sum_lt_sum_of_nonempty ‹_› fun a _ => hne (c a)
      _ = S.card * m := by rw [Finset.sum_const, smul_eq_mul]
  omega
