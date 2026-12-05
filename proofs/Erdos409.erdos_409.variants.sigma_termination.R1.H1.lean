import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1

/-! An orbit that avoids primes grows by at least one at each iteration. -/

private theorem composite_step_grows {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) :
    m < (∑ d ∈ m.divisors, d) - 1 := by
  have hpos : 1 ≤ ∑ d ∈ m.properDivisors, d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)
  have hne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp hc
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H1 := by
  intro bounded n hn
  obtain ⟨B, hB⟩ := bounded n hn
  simp only [ArithmeticFunction.sigma_one_apply]
  let f := fun m : ℕ => (∑ d ∈ m.divisors, d) - 1
  change ∃ i, (f^[i] n).Prime
  by_contra! avoids
  have grows (i : ℕ) : n + i ≤ f^[i] n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h := composite_step_grows (m := f^[i] n) (by omega) (avoids i)
      change n + (i + 1) ≤ (∑ d ∈ (f^[i] n).divisors, d) - 1
      omega
  exact (Nat.not_lt_of_ge (hB B)) (lt_of_lt_of_le (by omega) (grows B))
