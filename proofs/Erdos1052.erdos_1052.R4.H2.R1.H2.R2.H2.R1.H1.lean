import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro q e p he _ hpq hpQ
  let Q := (1 + q ^ e) / (1 + q)
  have hdiv : 1 + q ∣ 1 + q ^ e := by
    simpa using he.nat_add_dvd_pow_add_pow 1 q
  have hmul : (1 + q) * Q = 1 + q ^ e := Nat.mul_div_cancel' hdiv
  have hmulZ : (1 + (q : ℤ)) * (Q : ℤ) = 1 + (q : ℤ) ^ e := by exact_mod_cast hmul
  have hs := geom_sum_mul_neg (-(q : ℤ)) e
  rw [he.neg_pow, sub_neg_eq_add, sub_neg_eq_add, mul_comm] at hs
  have hQ : (Q : ℤ) = ∑ i ∈ Finset.range e, (-(q : ℤ)) ^ i :=
    mul_left_cancel₀ (by positivity) (hmulZ.trans hs.symm)
  have hqZ : (1 : ZMod p) + q = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1 + q) p).2 hpq
  have hbase : -(q : ZMod p) = 1 := by
    rw [eq_comm, eq_neg_iff_add_eq_zero]
    exact hqZ
  have hcast := congrArg (fun t : ℤ => (t : ZMod p)) hQ
  push_cast at hcast
  have heQ : (Q : ZMod p) = e := by simpa [hbase] using hcast
  exact (ZMod.natCast_eq_zero_iff e p).1
    (heQ.symm.trans ((ZMod.natCast_eq_zero_iff Q p).2 hpQ))
