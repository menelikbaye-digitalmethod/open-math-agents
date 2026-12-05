import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Exponent Dichotomy and Quadratic Residue Filter for Binary-Odd Prime Collisions

For `Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.H1`, given a unitary perfect number `n` with
at least 4 odd simple primes, a prime `p` strictly dividing `2 ^ v_2(n) + 1`, and an odd
prime `q ∣ n` with `p ∣ q ^ v_q(n) + 1`:
- `4 ≤ n.factorization 2` (since `n.factorization 2 ≤ 3` forces `n ∈ {6, 60, 90}`, each
  having at most 2 odd simple primes).
- `p ≠ 2`, `p ≠ q`, and `p ^ 2 ∣ n` (from the two distinct factors `2 ^ v_2(n) + 1` and
  `q ^ v_q(n) + 1` in the unitary divisor product `2 * n`).
- Splitting by the exponent `e = n.factorization q`:
  - `H1`: `e = 1` (`q` simple), forcing `2 * p ∣ q + 1`.
  - `H2`: `3 ≤ e` and `Odd e`, giving `q ^ 3 ∣ n` alongside `p ^ 2 ∣ n`.
  - `H3`: `2 ≤ e` and `Even e`, forcing `p % 4 = 1` since `-1` is a square modulo `p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect small_two_exponent)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2 (reverse_seed_data)

private lemma mod_four_eq_one_of_dvd_sq_add_one {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ x ^ 2 + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod p), by linear_combination -hz⟩
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  omega

private lemma primeFactors_subset_235 {n : ℕ} (h : n = 6 ∨ n = 60 ∨ n = 90) :
    n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
  intro p hp
  obtain ⟨hp', hd, -⟩ := Nat.mem_primeFactors.mp hp
  have hd30 : p ∣ 2 * (3 * 5) := by
    rcases h with rfl | rfl | rfl
    · exact hd.trans (by norm_num : 6 ∣ 2 * (3 * 5))
    · have h1 : p ∣ (2 * 2) * (3 * 5) := hd
      rcases hp'.dvd_mul.mp h1 with h2 | h35
      · exact (hp'.dvd_mul.mp h2).elim (fun h => h.mul_right _) (fun h => h.mul_right _)
      · exact h35.mul_left 2
    · have h1 : p ∣ 2 * ((3 * 3) * 5) := hd
      rcases hp'.dvd_mul.mp h1 with h2 | h45
      · exact h2.mul_right _
      · rcases hp'.dvd_mul.mp h45 with h9 | h5
        · exact ((hp'.dvd_mul.mp h9).elim (fun h => h.mul_right _) (fun h => h.mul_right _)).mul_left 2
        · exact (h5.mul_left 3).mul_left 2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hp'.dvd_mul.mp hd30 with h2 | h35
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h2)
  · rcases hp'.dvd_mul.mp h35 with h3 | h5
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h5))

private lemma card_simple_lt_four_of_small {n : ℕ} (h : n = 6 ∨ n = 60 ∨ n = 90) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card < 4 := by
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆
      ({2, 3, 5} : Finset ℕ) := (Finset.filter_subset _ _).trans (primeFactors_subset_235 h)
  have hcard : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hle := Finset.card_le_card hsub
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n →
    p ∣ 2 ^ n.factorization 2 + 1 → ¬ p ^ 2 ∣ 2 ^ n.factorization 2 + 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → n.factorization q = 1 →
    2 * p ∣ q + 1 → p ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n →
    p ∣ 2 ^ n.factorization 2 + 1 → ¬ p ^ 2 ∣ 2 ^ n.factorization 2 + 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q →
    3 ≤ n.factorization q → Odd (n.factorization q) → q ^ 3 ∣ n →
    p ∣ q ^ n.factorization q + 1 → p ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → p ^ 2 ∣ n →
    p ∣ 2 ^ n.factorization 2 + 1 → ¬ p ^ 2 ∣ 2 ^ n.factorization 2 + 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q →
    2 ≤ n.factorization q → Even (n.factorization q) → q ^ 2 ∣ n →
    p ∣ q ^ n.factorization q + 1 → p ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hcard p hp hpd hpn2 q hqmem hq2 hpq => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha4 : 4 ≤ n.factorization 2 := by
    by_contra hlt
    have hsm := small_two_exponent hn (by omega)
    have := card_simple_lt_four_of_small hsm
    omega
  obtain ⟨h2mem, hcop2, -⟩ := reverse_seed_data hn
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hpd
    norm_num at h1
  have hbal : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hpsq : p ^ 2 ∣ n := by
    have hsub : ({2, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h2mem
      · exact hqmem
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
    rw [Finset.prod_pair hq2.symm, hbal] at hd
    have h1 : p ∣ 1 + 2 ^ n.factorization 2 := by rwa [add_comm]
    have h2 : p ∣ 1 + q ^ n.factorization q := by rwa [add_comm]
    have hp2_2n : p ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul h1 h2).trans hd
    have hpcop : Nat.Coprime (p ^ 2) 2 :=
      ((hp.coprime_iff_not_dvd.mpr (fun hd2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2))).pow_left 2)
    exact hpcop.dvd_of_dvd_mul_left hp2_2n
  obtain ⟨hqprime, hqn, -⟩ := Nat.mem_primeFactors.mp hqmem
  have hqe1 : 1 ≤ n.factorization q := (hqprime.dvd_iff_one_le_factorization hn0).mp hqn
  have hpneq : p ≠ q := by
    rintro rfl
    have hqp : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := (Nat.dvd_add_right hqp).mp hpq
    exact hp.not_dvd_one h1
  by_cases he1 : n.factorization q = 1
  · rw [he1, pow_one] at hpq
    have hqodd : q % 2 = 1 := by
      have := hqprime.eq_two_or_odd
      omega
    have h2q : 2 ∣ q + 1 := by omega
    have hcop_2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
    have h2pq : 2 * p ∣ q + 1 := hcop_2p.mul_dvd_of_dvd_of_dvd h2q hpq
    exact (hA1 n hn hcard ha4 p hp hp2 hpsq hpd hpn2 q hqmem hq2 hpneq he1 h2pq).trans
      (le_max_left _ _)
  · have he2 : 2 ≤ n.factorization q := by omega
    rcases Nat.even_or_odd (n.factorization q) with heven | hodd
    · have hqsq : q ^ 2 ∣ n := (hqprime.pow_dvd_iff_le_factorization hn0).mpr he2
      obtain ⟨k, hk⟩ := heven
      have hsqd : p ∣ (q ^ k) ^ 2 + 1 := by
        have hpow : (q ^ k) ^ 2 = q ^ n.factorization q := by
          rw [← pow_mul, hk, mul_two]
        rwa [hpow]
      have hp4 : p % 4 = 1 := mod_four_eq_one_of_dvd_sq_add_one hp hp2 hsqd
      exact (hA3 n hn hcard ha4 p hp hp4 hpsq hpd hpn2 q hqmem hq2 hpneq he2 ⟨k, hk⟩ hqsq hpq).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have he3 : 3 ≤ n.factorization q := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hqcu : q ^ 3 ∣ n := (hqprime.pow_dvd_iff_le_factorization hn0).mpr he3
      exact (hA2 n hn hcard ha4 p hp hp2 hpsq hpd hpn2 q hqmem hq2 hpneq he3 hodd hqcu hpq).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1
