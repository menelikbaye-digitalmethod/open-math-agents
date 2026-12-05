import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R3
-- Credit: @DataCraftsmanAU
-- Expand F into monomials: each partial derivative of a monomial is a monomial of no larger degree.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R3.H3 := by
  intro F
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Fin.sum_univ_two, Finsupp.tsub_apply, Finsupp.single_apply, id]
  omega
