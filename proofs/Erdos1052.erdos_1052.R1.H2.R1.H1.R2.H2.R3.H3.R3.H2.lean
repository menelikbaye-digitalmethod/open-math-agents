import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R3.
-- Uses prod_eq_two_mul and prod_primeFactors_pow_self of reduction Erdos1052.erdos_1052.R1.
-- The order bound is the usual multiplicative order argument in ZMod q.

namespace OMA.E1052OrderStep

-- A unitary perfect number is even.
theorem two_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hodd
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
    have hpo : Odd p := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hpo.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hn1 : n ≠ 1 := by
    intro h1
    rw [h1] at hprod
    simp at hprod
  have hp : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn0⟩
  rw [← Finset.mul_prod_erase _ _ hp] at hprod
  by_cases hE : n.primeFactors.erase n.minFac = ∅
  · have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase _ _ hp, hE, Finset.prod_empty, mul_one] at hself
    rw [hE, Finset.prod_empty, mul_one] at hprod
    omega
  · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    rw [← Finset.mul_prod_erase _ _ hr] at hprod
    obtain ⟨u, hu⟩ := hev _ hp
    obtain ⟨v, hv⟩ := hev r (Finset.mem_of_mem_erase hr)
    rw [hu, hv] at hprod
    apply hodd
    refine ⟨u * v * ∏ x ∈ (n.primeFactors.erase n.minFac).erase r, (1 + x ^ n.factorization x), ?_⟩
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
    rw [← hprod]
    ring

theorem two_not_dvd {a : ℕ} (ha : 0 < a) : ¬ 2 ∣ 2 ^ a + 1 := by
  intro h
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h
  omega

-- Every prime factor q of 2^a + 1 is 1 modulo 2^(v2(a)+1).
theorem order_bound {a q : ℕ} (ha : 0 < a) (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hd
    exact two_not_dvd ha hd
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have h1 : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 a ∣ a := pow_padicValNat_dvd
  have hy : ((2 : ZMod q) ^ m) ^ (2 ^ padicValNat 2 a) = -1 := by
    rw [← pow_mul, mul_comm, ← hm]
    exact h1
  have hnot : ¬ ((2 : ZMod q) ^ m) ^ (2 ^ padicValNat 2 a) = 1 := by
    rw [hy]
    exact ZMod.neg_one_ne_one
  have hfin : ((2 : ZMod q) ^ m) ^ (2 ^ (padicValNat 2 a + 1)) = 1 := by
    rw [pow_succ, pow_mul, hy]
    norm_num
  have hord : orderOf ((2 : ZMod q) ^ m) = 2 ^ (padicValNat 2 a + 1) :=
    orderOf_eq_prime_pow hnot hfin
  have hy0 : (2 : ZMod q) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hy
    exact one_ne_zero (neg_eq_zero.mp hy.symm)
  have hfer := ZMod.pow_card_sub_one_eq_one hy0
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hfer

end OMA.E1052OrderStep

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R3.H2 := by
  intro n hn
  have h2 := OMA.E1052OrderStep.two_dvd hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn0 h2
  refine ⟨ha, ?_, ?_⟩
  · have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
    have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← Finset.mul_prod_erase _ _ h2mem, hf] at hprod
    have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n :=
      Dvd.intro _ (by rw [add_comm]; exact hprod)
    have hne1 : 2 ^ padicValNat 2 n + 1 ≠ 1 := by
      have := Nat.one_le_two_pow (n := padicValNat 2 n)
      omega
    have hq : (2 ^ padicValNat 2 n + 1).minFac.Prime := Nat.minFac_prime hne1
    have hqd : (2 ^ padicValNat 2 n + 1).minFac ∣ 2 ^ padicValNat 2 n + 1 := Nat.minFac_dvd _
    have hq2 : (2 ^ padicValNat 2 n + 1).minFac ≠ 2 := by
      intro h
      rw [h] at hqd
      exact OMA.E1052OrderStep.two_not_dvd ha hqd
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1).minFac 2 :=
      (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have hqn : (2 ^ padicValNat 2 n + 1).minFac ∣ n := hcop.dvd_of_dvd_mul_left (hqd.trans hdvd)
    exact ⟨_, Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩, hqd⟩
  · intro q hq hd
    have hb := OMA.E1052OrderStep.order_bound ha hq hd
    refine ⟨hb, ?_⟩
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hd
      exact OMA.E1052OrderStep.two_not_dvd ha hd
    have := hq.two_le
    have hle := Nat.le_of_dvd (by omega) hb
    omega
