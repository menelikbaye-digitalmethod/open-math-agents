import OMAReductions.R_Erdos413_erdos_413_parts_i_R1

open ArithmeticFunction
open scoped ArithmeticFunction.omega

private theorem count_le_log (m : ℕ) : m.primeFactors.card ≤ Nat.log 2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  exact Nat.le_log_of_pow_le (by decide)
    ((Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

theorem OMA.solution : OMA.R_Erdos413_erdos_413_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, test⟩ := h (N+1)
  refine ⟨n, ?_, by omega⟩
  intro m hm
  change (m : ℝ) + (ω m : ℝ) ≤ n
  rw [cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  exact_mod_cast (show m + m.primeFactors.card ≤ n by
    by_cases small : n-m ≤ Nat.log 2 n
    · have bound := test (n-m) (by omega) small
      rw [show n-(n-m)=m by omega] at bound
      omega
    · have := (count_le_log m).trans (Nat.log_mono_right hm.le)
      omega)
