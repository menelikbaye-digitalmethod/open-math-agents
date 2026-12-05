import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R3.H2.R1
-- Credit: @shtorin
-- Uses the merged balance equation prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1 (credit: adammcarter):
-- ∏_{p^a ‖ n} (1 + p^a) = 2n. Taking 2-adic valuations, every odd p contributes at least 1, and at least 2
-- when p ≡ 3 (mod 4) with a odd; the factor 1 + 2^k is odd.

namespace OMA.Step1052TwoAdic

open Finset

theorem one_le_fact {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ a).factorization 2 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have h2 : 2 ∣ 1 + p ^ a := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hne : 1 + p ^ a ≠ 0 := by omega
  have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne (k := 1)).mp (by simpa using h2)
  exact this

theorem two_le_fact {p a : ℕ} (h : p % 4 = 3) (ha : Odd a) :
    2 ≤ (1 + p ^ a).factorization 2 := by
  have h4 : 4 ∣ 1 + p ^ a := by
    obtain ⟨k, rfl⟩ := ha
    have hsq : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, h]
    have : p ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, h]
      simp
    omega
  have hne : 1 + p ^ a ≠ 0 := by omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne (k := 2)).mp (by simpa using h4)

/-- The 2-adic valuation of the balance equation, summed over all prime factors. -/
theorem sum_fact_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpos : 0 < n := hn.2
  have h := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finset_sum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at h
  omega

theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  by_contra h2
  have hk : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp (by simpa using h2)
  have hsum := sum_fact_eq hn
  rw [hk] at hsum
  have hO : n.primeFactors.card ≤ 1 := by
    calc n.primeFactors.card = ∑ p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact one_le_fact (Nat.prime_of_mem_primeFactors hp) (fun e => h2 (e ▸ hp))
      _ = 1 := hsum
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hO with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at hprod hself
    simp at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp] at hprod hself
    simp at hprod hself
    have hpp : p ∈ n.primeFactors := by simp [hp]
    have hpr := Nat.prime_of_mem_primeFactors hpp
    have hfp : 0 < n.factorization p :=
      hpr.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpp)
    have hp1 : 2 ≤ p ^ n.factorization p :=
      le_trans hpr.two_le (Nat.le_self_pow hfp.ne' p)
    omega

end OMA.Step1052TwoAdic

open OMA.Step1052TwoAdic in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn _
  have hpos : 0 < n := hn.2
  have h2 := two_mem hn
  have hk : 1 ≤ n.factorization 2 := by
    have := Nat.dvd_of_mem_primeFactors h2
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hpos.ne').mp this
  have hsumO : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have hsum := sum_fact_eq hn
    rw [← Finset.add_sum_erase _ _ h2] at hsum
    have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      obtain ⟨j, hj⟩ : ∃ j, n.factorization 2 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
      rw [hj, pow_succ]
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd] at hsum
    omega
  refine ⟨hk, ?_, hsumO, ?_⟩
  · rw [← Nat.factorization_def n Nat.prime_two]
    omega
  · rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hsumO]
    apply Finset.sum_le_sum
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    split_ifs with hc
    · exact two_le_fact hc.1 hc.2
    · exact one_le_fact hpr hp2
