import OMAReductions.R_Erdos1003_erdos_1003_R1

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, _, eq⟩ := h (N+1)
  have pos (m : ℕ) : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨n, ?_, by omega⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos n) (pos (n+1)))
  rw [← Nat.totient_mul_prod_primeFactors n, ← Nat.totient_mul_prod_primeFactors (n+1)] at eq
  simpa only [mul_assoc, mul_left_comm, mul_comm] using eq
