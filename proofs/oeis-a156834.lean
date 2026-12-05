import OMAStatements.S_oeis_a156834

open OMA.S_oeis_a156834 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a156834.main := by
  refine fun n hn => ⟨fun h => by_contra fun hnp => ?_, fun hp => ?_⟩
  · obtain ⟨d, ⟨e, rfl⟩, hd, hdn⟩ := exists_dvd_of_not_prime2 hn hnp
    have := (lt_mul_iff_one_lt_right (by omega)).1 hdn
    refine ((sum_totient _).symm.trans_lt (Finset.sum_lt_sum (fun m hm => Nat.le_mul_of_pos_right _ (choose_pos (by have := div_pos (le_of_dvd (by omega) (mem_divisors.1 hm).1) (pos_of_mem_divisors hm); omega))) ⟨d, mem_divisors.2 ⟨dvd_mul_right _ _, by omega⟩, ?_⟩)).ne h.symm
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have := choose_le_choose (d-1) (show d ≤ d + e - 2 by omega)
    rw [choose_symm (by omega), choose_one_right] at this
    nlinarith [totient_pos.2 (by omega : 0 < d)]
  · simp [a, hp.divisors, Finset.sum_pair hp.one_lt.ne, totient_prime hp, hp.pos]
    omega
