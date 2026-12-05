import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R3
-- Adapted for Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R2.H3.R3.H3 from the merged proof proofs/Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H3.R3.H3.lean (same hypothesis, Apache-2.0); credits below are kept.

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H3.R3
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2_H3_R3.H3 := by
  intro F
  classical
  have h : MvPolynomial.pderiv 0 F =
      ∑ v ∈ F.support, MvPolynomial.pderiv 0 (MvPolynomial.monomial v (MvPolynomial.coeff v F)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [h]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro v hv
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hv)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum (fun j _ => by simp [Finsupp.tsub_apply])
