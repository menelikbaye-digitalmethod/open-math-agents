import OMAReductions.R_Erdos930_erdos_930_R1_H2_R1
-- Credit: @Oceanswave
/-! A natural number with prime valuation `1` at some prime cannot be a perfect `l`-th power (`l > 1`). -/

theorem OMA.solution : OMA.R_Erdos930_erdos_930_R1_H2_R1.H1 := by
  rintro r I₁ I₂ ⟨p, _, hp⟩ ⟨m, l, hl, hm⟩
  rw [← hm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
  exact (by omega : l ≠ 1) (Nat.eq_one_of_mul_eq_one_right hp)
