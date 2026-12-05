import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H1

Take `2`-adic valuations in `∏_{p ∣ n} (1 + p ^ e_p) = 2 n` (`prod_eq_two_mul` of reduction Erdos1052.erdos_1052.R1). The factor at `p = 2` is `1 + 2 ^ a` with `a ≥ 1`, which is odd, so `a + 1 = ∑_{p odd} v₂(1 + p ^ e_p)` (if `2 ∤ n` the sum is already over odd primes and `a = 0`). Each odd `p ^ e` makes `1 + p ^ e` even.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R2
-- Credit: @SulkBash

namespace Erdos1052UnitaryV2

/-- The `2`-adic valuation of the unitary-sum product `∏ (1 + p ^ e) = 2 n`
(`prod_eq_two_mul`, from reduction `Erdos1052.erdos_1052.R1`). -/
theorem v2_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply',
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hfac
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at hfac
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : 0 < n.factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h2)
      have h2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos.ne'
      generalize 2 ^ n.factorization 2 = w at h2d ⊢
      omega
    rw [hodd] at hfac
    omega
  · rw [Finset.erase_eq_of_notMem h2]
    have : n.factorization 2 = 0 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact padicValNat.eq_zero_of_not_dvd (fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩))
    omega

/-- Every odd unitary factor `1 + p ^ e` is even. -/
theorem one_le_v2 {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev

end Erdos1052UnitaryV2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H1 :=
  fun _ hn => ⟨Erdos1052UnitaryV2.v2_sum hn, fun _ hp => Erdos1052UnitaryV2.one_le_v2 hp⟩
