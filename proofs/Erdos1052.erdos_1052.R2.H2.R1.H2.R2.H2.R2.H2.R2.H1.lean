-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R2.H2.R2.H1
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R2.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  intro q e a S hq ha hS hbal
  have hq0 : q ≠ 0 := by rcases hq with ⟨k, rfl⟩; omega
  have hqe : ¬ 2 ∣ q ^ e := by
    intro h
    have h2 := Nat.prime_two.dvd_of_dvd_pow h
    rcases hq with ⟨k, rfl⟩
    omega
  have hA : ¬ 2 ∣ 1 + 2 ^ a := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    omega
  have hP1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hodd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    have e2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 h2p
    exact (hS p hp).2 e2.symm
  have hS1 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hx1 : (1 + 2 ^ a) * (1 + q ^ e) ≠ 0 := by positivity
  have hx2 : (1 + 2 ^ a) ≠ 0 := by positivity
  have hx3 : (1 + q ^ e) ≠ 0 := by positivity
  have hy0 : (2 : ℕ) ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hy1 : q ^ e ≠ 0 := pow_ne_zero _ hq0
  have hy2 : 2 ^ (a + 1) * q ^ e ≠ 0 := mul_ne_zero hy0 hy1
  have hv := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul hx1 hP1, Nat.factorization_mul hx2 hx3,
    Nat.factorization_mul hy2 hP, Nat.factorization_mul hy0 hy1] at hv
  simp only [Finsupp.add_apply] at hv
  rw [hS1, Nat.factorization_eq_zero_of_not_dvd hqe, Nat.factorization_eq_zero_of_not_dvd hA,
    Nat.factorization_eq_zero_of_not_dvd hodd] at hv
  simp only [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
    smul_eq_mul, mul_one] at hv
  omega
