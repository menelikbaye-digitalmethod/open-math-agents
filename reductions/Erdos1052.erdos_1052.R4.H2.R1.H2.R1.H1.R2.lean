import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2

-- The primitive divisor at exponent 2 * e divides the plus factor.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + q ^ e ∧
      ∀ k : ℕ, 0 < k → k < 2 * e → ¬ r ∣ q ^ k - 1

-- Count the sources of primitive-divisor pairs inside the prime support of n.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    (n.primeFactors.filter (fun q =>
      q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      ∃ r ∈ n.primeFactors, r ∣ 1 + q ^ n.factorization q ∧
        ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1.H1 := by
  rintro hprim ⟨D, hD⟩
  refine ⟨D, fun n hn hthree _ => ?_⟩
  apply le_trans _ (hD n hn hthree)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqmem, hne, he, hodd, hmod, _, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨r, hr, hrne, hdvd, hmin⟩ :=
    hprim q _ (Nat.prime_of_mem_primeFactors hqmem) hne he hodd
  have hfactor : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqmem
  have hrn : r ∣ n := (hr.dvd_mul.mp (hdvd.trans hfactor)).resolve_left
    (fun h => hrne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  refine Finset.mem_filter.mpr ⟨hqmem, hne, hmod, he, hodd, r, ?_, hdvd, ?_⟩
  · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  · intro k hk
    exact hmin k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2
