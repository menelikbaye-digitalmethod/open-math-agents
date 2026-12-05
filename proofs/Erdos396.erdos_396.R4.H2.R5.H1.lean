import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

/-! The central binomial valuation counts base-`p` carries. -/

-- Original proof by @Oceanswave.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H1 := by
  intro p n hp _
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Finset.Ico_add_one_right_eq_Icc] using
    (Nat.factorization_choose' (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _))
