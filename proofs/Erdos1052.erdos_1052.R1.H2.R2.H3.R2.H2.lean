import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H2

If `a = v₂(n) = 0` then `q ∣ 2` forces `q = 2`, contradicting `q ≡ 1 (mod 8)`; so `2 ∣ n` and the factor `1 + 2 ^ a` of `∏ (1 + p ^ e_p) = 2 n` gives `q ∣ 2 n`, hence `q ∣ n` (`q` odd) and `q ∈ n.primeFactors.erase 2`. A prime `q ≡ 1 (mod 8)` is at least `17`, and `q ^ e ≡ 1 (mod 8)` gives `1 + q ^ e ≡ 2 (mod 8)`, i.e. `v₂(1 + q ^ e) = 1`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H2 := by
  intro n hn h8 q hq hqd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hq8 := h8 q hq hqd
  have hq2 : q ≠ 2 := by omega
  have ha : padicValNat 2 n ≠ 0 := by
    intro h0
    rw [h0] at hqd
    have := Nat.le_of_dvd (by norm_num) hqd
    have := hq.two_le
    interval_cases q <;> omega
  have h2n : 2 ∣ n := by
    by_contra h
    exact ha (padicValNat.eq_zero_of_not_dvd h)
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2pf
  rw [← Nat.factorization_def n Nat.prime_two] at hqd
  have hq2n : q ∣ 2 * n := (show q ∣ 1 + 2 ^ n.factorization 2 by rw [add_comm]; exact hqd).trans hfdvd
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  refine ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    interval_cases q <;> first | omega | (exfalso; norm_num at hq)
  · have hpow : q ^ n.factorization q % 8 = 1 := by
      rw [Nat.pow_mod, hq8]
      simp
    have hx : (1 + q ^ n.factorization q) = 2 * ((1 + q ^ n.factorization q) / 2) := by omega
    have hyodd : ¬ 2 ∣ (1 + q ^ n.factorization q) / 2 := by omega
    have hy0 : (1 + q ^ n.factorization q) / 2 ≠ 0 := by omega
    rw [hx, Nat.factorization_mul (by norm_num) hy0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hyodd]
