import OMAReductions.R_Erdos675_erdos_675_parts_i_R1

-- Credit: @Oceanswave
/-! Fermat two-squares prime-parity equivalence bridge (`Erdos675.erdos_675.parts.i.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos675_erdos_675_parts_i_R1.H1 := by
  intro h2
  have hset :
      {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)} =
      {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    rw [Nat.eq_sq_add_sq_iff]
    constructor
    · intro h q hq_mem hq3
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hfac := h q hqp hq3
      rwa [Nat.factorization_def m hqp] at hfac
    · intro h q hqp hq3
      by_cases hq_mem : q ∈ m.primeFactors
      · rw [Nat.factorization_def m hqp]
        exact h q hq_mem hq3
      · rw [← Nat.support_factorization] at hq_mem
        rw [Finsupp.notMem_support_iff.mp hq_mem]
        exact ⟨0, rfl⟩
  rwa [← hset]
