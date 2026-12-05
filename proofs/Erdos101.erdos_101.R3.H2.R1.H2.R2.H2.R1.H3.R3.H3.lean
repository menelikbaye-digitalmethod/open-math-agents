import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R3

open MvPolynomial

private lemma pderiv_totalDegree_le (i : Fin 2) (F : MvPolynomial (Fin 2) ℝ) :
    (pderiv i F).totalDegree ≤ F.totalDegree := by
  classical
  have hF : F = ∑ v ∈ F.support, monomial v (F.coeff v) := as_sum F
  conv_lhs => rw [hF, map_sum]
  refine totalDegree_finsetSum_le (R := ℝ) (σ := Fin 2) (d := F.totalDegree) ?_
  intro t ht
  rw [pderiv_monomial]
  refine le_trans (totalDegree_monomial_le _ _) ?_
  have hsub : (t - Finsupp.single i (1 : ℕ)).sum (fun _ e => e) ≤ t.sum (fun _ e => e) := by
    rw [Finsupp.sum, Finsupp.sum]
    have hsupport : (t - Finsupp.single i (1 : ℕ)).support ⊆ t.support := by
      intro a ha
      rw [Finsupp.mem_support_iff] at ha ⊢
      intro h0
      apply ha
      change t a - (Finsupp.single i (1 : ℕ)) a = 0
      rw [h0, Nat.zero_sub]
    calc
      ∑ a ∈ (t - Finsupp.single i (1 : ℕ)).support, (t - Finsupp.single i (1 : ℕ)) a
          ≤ ∑ a ∈ (t - Finsupp.single i (1 : ℕ)).support, t a := by
        refine Finset.sum_le_sum ?_
        intro a _
        change t a - (Finsupp.single i (1 : ℕ)) a ≤ t a
        exact Nat.sub_le _ _
      _ ≤ ∑ a ∈ t.support, t a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupport (fun a _ _ => Nat.zero_le _)
  exact le_trans hsub (le_totalDegree ht)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R3.H3 := by
  intro F
  exact pderiv_totalDegree_le 0 F
