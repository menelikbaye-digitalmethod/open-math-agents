import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1.H1 := by
  intro d k a T hd ha hk hT hbal
  have hd0 : d ≠ 0 := by rcases hd with ⟨j, rfl⟩; omega
  have hdodd : ¬ 2 ∣ d := by rcases hd with ⟨j, rfl⟩; omega
  have hP1 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hodd : ¬ 2 ∣ ∏ p ∈ T, p := by
    intro h
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    have e : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT p hp).1).1 h2p
    exact (hT p hp).2.1 e.symm
  have hA : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨j, hj⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [hj, pow_succ]
    omega
  have hv := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (by positivity) hP1,
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ two_ne_zero) hd0) hP,
    Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hd0,
    Nat.factorization_prod (fun p _ => by positivity)] at hv
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one,
    Nat.factorization_eq_zero_of_not_dvd hdodd, Nat.factorization_eq_zero_of_not_dvd hodd,
    Nat.factorization_eq_zero_of_not_dvd hA] at hv
  omega
