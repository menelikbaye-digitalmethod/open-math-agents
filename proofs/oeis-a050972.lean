import OMAStatements.S_oeis_a050972

/-! The friendly pair is 42 and 544635. A bounded subset certificate proves
practicality at 42. The larger number cannot represent 2 with distinct divisors. -/

open OMA.S_oeis_a050972 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a050972.main) := by
  intro h
  have h42 : IsPractical 42 := by
    have cert : ∀ k : Fin 43, ∃ s ∈ (42 : ℕ).divisors.powerset, ∑ d ∈ s, d = k.val := by
      decide +kernel
    refine ⟨by decide, fun k _ hk => ?_⟩
    obtain ⟨s, hs, hsum⟩ := cert ⟨k, by omega⟩
    exact ⟨s, mem_powerset.mp hs, hsum⟩
  have hb : IsPractical 544635 := by
    apply h 42 544635 (by decide) (by decide) _ h42
    simp only [sigma, ← ArithmeticFunction.sigma_one_apply]
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (n := 544635) (by decide)]
    decide +kernel
  obtain ⟨s, hs, hsum⟩ := hb.2 2 (by decide) (by decide)
  have hsub : s ⊆ {1} := by
    intro d hd
    have hl : d ≤ 2 := (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd).trans_eq hsum
    have hv := Nat.dvd_of_mem_divisors (hs hd)
    interval_cases d <;> norm_num at *
  have hle := sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
  simp [id, hsum] at hle
