import OMAReductions.R_Erdos386_erdos_386_R1

theorem OMA.solution : OMA.R_Erdos386_erdos_386_R1.H1 := by
  intro h
  rw [Nat.frequently_atTop_iff_infinite]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, k, hk2, hkn, p, q, -, hsq, hpf⟩ := h (B + 1)
  have hmem : n ∈ {n : ℕ | ∃ k ≥ 2, k ≤ n - 2 ∧ ∃ p q : ℕ,
      n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i} := by
    refine ⟨k, hk2, by omega, p, q, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf,
      Finset.prod_image (fun a _ b _ hab => Nat.nth_injective Nat.infinite_setOfPred_prime hab)]
  have := hB hmem
  omega
