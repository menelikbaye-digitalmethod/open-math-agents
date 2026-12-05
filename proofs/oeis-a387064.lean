import OMAStatements.S_oeis_a387064
open Finset

-- Rows r < p^k contribute nothing (v_p C(r,j) <= log_p r < k); in row p^k, v_p C(p^k,j) = k - v_p j,
-- so the entries counted are the j < p^k coprime to p^k, i.e. totient (p^k).
theorem OMA.solution : type_of% @OMA.S_oeis_a387064.main := fun p k hp hk => by
  rw [OMA.S_oeis_a387064.a, sum_range_succ, sum_eq_zero fun r hr => ?_, zero_add, range_add_one, filter_insert, if_neg, mul_comm, ← Nat.totient_prime_pow hp hk, Nat.totient]
  · exact congrArg card <| filter_congr fun j hj => by
      rcases j.eq_zero_or_pos with rfl | h
      · simp
      simp at hj
      rw [hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hj.le), Nat.factorization_choose_prime_pow hp hj.le h.ne', Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd, hp.dvd_iff_one_le_factorization h.ne']
      omega
  · simp [hp.ne_one]
    omega
  · simp at hr ⊢
    intro j hj h
    exact lt_irrefl k (((hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hj)).1 h).trans_lt (Nat.factorization_choose_le_log.trans_lt (Nat.log_lt_of_lt_pow' (by omega) hr)))
