import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4
import Mathlib

open Finset

namespace OMA.Proof_Erdos1052_R2_H2_R2_H1_R3_H3_R2_H1_R4_H1

private lemma two_pow_mod_seventeen (k : ℕ) : (2 ^ (8 * k + 4)) % 17 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8 * (k + 1) + 4 = (8 * k + 4) + 8 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma seventeen_dvd_two_pow_add_one {a : ℕ} (ha : a % 8 = 4) : 17 ∣ 2 ^ a + 1 := by
  have h1 : a = 8 * (a / 8) + 4 := by omega
  have h2 : (2 ^ a) % 17 = 16 := by
    rw [h1]
    exact two_pow_mod_seventeen (a / 8)
  apply Nat.dvd_of_mod_eq_zero
  omega

private lemma ordCompl_two_of_mod_eight_eq_two {n : ℕ} (hn : n % 8 = 2) :
    ordCompl[2] n = n / 2 := by
  have hne : n ≠ 0 := by omega
  have hd1 : 2 ^ 1 ∣ n := by omega
  have hd2 : ¬ 2 ^ 2 ∣ n := by omega
  have hge : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hd1
  have hlt : ¬ 2 ≤ n.factorization 2 := fun h =>
    hd2 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  have hfact : n.factorization 2 = 1 := by omega
  change n / 2 ^ n.factorization 2 = n / 2
  rw [hfact, pow_one]

private lemma not_nine_dvd_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ¬ 9 ∣ ∏ q ∈ S, q := by
  intro h9
  by_cases h3 : 3 ∈ S
  · have hprod : ∏ q ∈ S, q = 3 * ∏ q ∈ S.erase 3, q :=
      (Finset.mul_prod_erase S id h3).symm
    rw [hprod] at h9
    have h3dvd : 3 ∣ ∏ q ∈ S.erase 3, q :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (by simpa [show (9 : ℕ) = 3 * 3 by decide] using h9)
    obtain ⟨q, hqmem, hq3⟩ := (Nat.prime_three.prime.dvd_finset_prod_iff _).mp h3dvd
    have hqp : q.Prime := hS q (Finset.mem_of_mem_erase hqmem)
    have hqeq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hq3).symm
    exact (Finset.mem_erase.mp hqmem).1 hqeq
  · have h3dvd : 3 ∣ ∏ q ∈ S, q := dvd_trans (by decide : 3 ∣ 9) h9
    obtain ⟨q, hqmem, hq3⟩ := (Nat.prime_three.prime.dvd_finset_prod_iff _).mp h3dvd
    have hqp : q.Prime := hS q hqmem
    have hqeq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hq3).symm
    exact h3 (hqeq ▸ hqmem)

end OMA.Proof_Erdos1052_R2_H2_R2_H1_R3_H3_R2_H1_R4_H1

open OMA.Proof_Erdos1052_R2_H2_R2_H1_R3_H3_R2_H1_R4_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4.H1 := by
  intro c a hc hpow ha S hS hdiv h17S
  have h17_dvd : 17 ∣ 2 ^ a + 1 := seventeen_dvd_two_pow_add_one ha
  have hord17 : ordCompl[2] (1 + 17) = 9 := by
    have h := ordCompl_two_of_mod_eight_eq_two (n := 18) (by decide)
    simpa using h
  have h9_prod : 9 ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [← hord17]
    exact Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1 + q)) h17S
  have h9_rhs : 9 ∣ c * ∏ q ∈ S, q :=
    dvd_trans (dvd_mul_of_dvd_right h9_prod (2 ^ a + 1)) hdiv
  have h3_c : 3 ∣ c := by
    by_contra h3nc
    have hcop3 : Nat.Coprime 3 c := Nat.prime_three.coprime_iff_not_dvd.mpr h3nc
    have hcop9 : Nat.Coprime 9 c := by
      simpa [show (9 : ℕ) = 3 ^ 2 by decide] using hcop3.pow_left 2
    have h9S : 9 ∣ ∏ q ∈ S, q := hcop9.dvd_of_dvd_mul_left h9_rhs
    exact not_nine_dvd_prod_primes S (fun q hq => (hS q hq).1) h9S
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h9_c : 9 ∣ c := by
    have hmem : 3 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_c, hc0⟩
    have hle : 2 ≤ c.factorization 3 := hpow 3 hmem
    have hsq : 3 ^ 2 ∣ c := (Nat.prime_three.pow_dvd_iff_le_factorization hc0).mpr hle
    simpa using hsq
  refine ⟨h9_c, ?_⟩
  intro p r hpS hrS hpr hp17 hr17 hpr_dvd hp8 hr8
  have h17p : Nat.Prime 17 := by decide
  have hpp : p.Prime := (hS p hpS).1
  have hrp : r.Prime := (hS r hrS).1
  have hcop17p : Nat.Coprime 17 p :=
    (Nat.coprime_primes h17p hpp).mpr (by omega)
  have hcop17r : Nat.Coprime 17 r :=
    (Nat.coprime_primes h17p hrp).mpr (by omega)
  have hcop17pr : Nat.Coprime 17 (p * r) := hcop17p.mul_right hcop17r
  have h17pr_dvd : 17 * p * r ∣ 2 ^ a + 1 := by
    rw [mul_assoc]
    exact hcop17pr.mul_dvd_of_dvd_of_dvd h17_dvd hpr_dvd
  refine ⟨h17pr_dvd, ?_⟩
  have hp_mem1 : p ∈ S.erase 17 := Finset.mem_erase.mpr ⟨by omega, hpS⟩
  have hr_mem2 : r ∈ (S.erase 17).erase p :=
    Finset.mem_erase.mpr ⟨hpr.symm, Finset.mem_erase.mpr ⟨by omega, hrS⟩⟩
  have hprod_S :
      ∏ q ∈ S, q = 17 * p * r * ∏ q ∈ ((S.erase 17).erase p).erase r, q := by
    have h1 := (Finset.mul_prod_erase S id h17S).symm
    have h2 := (Finset.mul_prod_erase (S.erase 17) id hp_mem1).symm
    have h3 := (Finset.mul_prod_erase ((S.erase 17).erase p) id hr_mem2).symm
    dsimp only [id] at h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hprod_ord :
      ∏ q ∈ S, ordCompl[2] (1 + q) =
        ordCompl[2] (1 + 17) * ordCompl[2] (1 + p) * ordCompl[2] (1 + r) *
          ∏ q ∈ ((S.erase 17).erase p).erase r, ordCompl[2] (1 + q) := by
    have h1 := (Finset.mul_prod_erase S (fun q => ordCompl[2] (1 + q)) h17S).symm
    have h2 := (Finset.mul_prod_erase (S.erase 17) (fun q => ordCompl[2] (1 + q)) hp_mem1).symm
    have h3 := (Finset.mul_prod_erase ((S.erase 17).erase p) (fun q => ordCompl[2] (1 + q)) hr_mem2).symm
    rw [h1, h2, h3]
    ring
  have hordp : ordCompl[2] (1 + p) = (1 + p) / 2 :=
    ordCompl_two_of_mod_eight_eq_two (by omega)
  have hordr : ordCompl[2] (1 + r) = (1 + r) / 2 :=
    ordCompl_two_of_mod_eight_eq_two (by omega)
  have hshift_dvd :
      9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [hprod_ord, hord17, hordp, hordr]
    exact dvd_mul_right _ _
  have hmul_dvd :
      (17 * p * r) * (9 * ((1 + p) / 2) * ((1 + r) / 2)) ∣
        (17 * p * r) * (c * ∏ q ∈ ((S.erase 17).erase p).erase r, q) := by
    have h1 : (17 * p * r) * (9 * ((1 + p) / 2) * ((1 + r) / 2)) ∣
        (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) :=
      Nat.mul_dvd_mul h17pr_dvd hshift_dvd
    have h2 := dvd_trans h1 hdiv
    rw [hprod_S] at h2
    simpa [mul_left_comm, mul_assoc, mul_comm] using h2
  have hpos : 0 < 17 * p * r := by
    have := hpp.pos
    have := hrp.pos
    positivity
  exact Nat.dvd_of_mul_dvd_mul_left hpos hmul_dvd
