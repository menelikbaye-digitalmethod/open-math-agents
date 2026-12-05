import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3
-- Credit: @itsdior01

namespace OMA.S_E1052_R3H1

-- The 2-adic balance: v_2(n) + 1 is the sum of v_2(1 + p^e) over the odd prime powers p^e || n.
theorem two_adic_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by omega
  have h1 := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod hne, Finset.sum_apply',
    Nat.factorization_mul (by norm_num) hpos.ne'] at h1
  simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at h1
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2] at h1
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hk : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp h2
      intro h
      rw [add_comm] at h
      have := (Nat.dvd_add_right (dvd_pow_self 2 hk)).mp h
      omega
    omega
  · rw [Finset.erase_eq_of_notMem h2]
    have : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
    omega

end OMA.S_E1052_R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro n hn h4 h3 S hS h128
  have hpos : 0 < n := hn.2
  have h3S : 3 ∉ S := fun h => by have := h128 3 h; omega
  have hf3 : n.factorization 3 = 1 := by
    have hge : 1 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mp (by simpa using h3)
    have hlt : ¬ 2 ≤ n.factorization 3 := by
      intro h
      apply h3S
      rw [hS]
      exact ⟨Nat.prime_three, by norm_num,
        (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mpr h⟩
    omega
  have hsum := OMA.S_E1052_R3H1.two_adic_sum hn
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩⟩
  have hterm : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [hf3]
    have : (1 + 3 ^ 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hle := Finset.single_le_sum (f := fun p => (1 + p ^ n.factorization p).factorization 2)
    (fun _ _ => Nat.zero_le _) h3mem
  simp only [hterm] at hle
  refine ⟨?_, hf3, hsum, ?_⟩
  · obtain ⟨k, hk⟩ := h4
    omega
  · intro h
    have := (Finset.mem_filter.mp h).2
    apply this
    have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two]
    simp
