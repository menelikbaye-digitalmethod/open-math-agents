import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1

/-! Check the first seven iterates using the factorization formula for the divisor sum. -/
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem table (block : Fin 13) : ∀ offset : Fin 23, ∃ i : Fin 7,
    (step^[i.val] (2 + 23 * block.val + offset.val)).Prime := by
  fin_cases block <;> decide +kernel

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1.H1 := by
  intro n hn hmax
  obtain ⟨i, hp⟩ := table ⟨(n-2)/23, by omega⟩ ⟨(n-2)%23, Nat.mod_lt _ (by decide)⟩
  exact ⟨i.val, by simpa only [step_eq,
    show 2 + 23 * ((n-2)/23) + (n-2)%23 = n by omega] using hp⟩
