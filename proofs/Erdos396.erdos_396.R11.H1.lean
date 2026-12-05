import OMAReductions.R_Erdos396_erdos_396_R11

open Finset Nat in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11.H1 := fun n p b hp hb => by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  rw [centralBinom_eq_two_mul_choose,
    factorization_choose hp (by omega) (log_lt_of_lt_pow (by omega) hb)]
  refine card_le_card fun j hj => ?_
  rw [mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  rw [show 2 * n - n = n by omega]
  by_contra!
  refine not_even_iff_odd.2 hj.2 ⟨n / p ^ j, ?_⟩
  rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith [mod_add_div n (p ^ j)],
    add_mul_div_left _ _ (pow_pos hp.pos j), div_eq_of_lt (by omega)]
  omega
