import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# 2-adic Dichotomy and Fermat Prime 65537 Valuation Boost

In `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2`, we have
`16 ∣ a` and `a % 64 ≠ 32` for `a = padicValNat 2 n`, so either `a % 32 = 16` or `64 ∣ a`.
- In `H1` (`a % 32 = 16`): `65537 ∣ 2^a + 1 ∣ 2 * n` forces `65537 ∈ S` (by the simple-prime
  gap `< 68378`), `80 ≤ a`, and the residue clause gives `Even (n.factorization 65537)`.
  Moreover, `1 + 65537^e ∣ 2 * n` excludes `5 ∣ 1 + 65537^e` (since `5 ∣ 19 + 1` and `5 ∉ S`),
  `17 ∣ 1 + 65537^e`, and `257 ∣ 1 + 65537^e` (both below `25000` and excluded by the gap),
  boosting the exponent to `16 ∣ n.factorization 65537`.
- In `H2` (`64 ∣ a`): writing `a = 2^t * u` with `6 ≤ t` and `Odd u` yields
  `2^(2^t) + 1 ∣ 2^a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

private lemma dvd_pow_add_one_of_odd_mul {b k : ℕ} (hk : Odd k) :
    b + 1 ∣ b ^ k + 1 := by
  have h := hk.nat_add_dvd_pow_add_pow b 1
  simpa using h

private lemma dvd_one_add_pow_of_mod {a p d e : ℕ} (hp : p ∣ a ^ d + 1) (hmod : e % (2 * d) = d) :
    p ∣ 1 + a ^ e := by
  have hdiv := Nat.div_add_mod e (2 * d)
  rw [hmod] at hdiv
  have hq : e = d * (2 * (e / (2 * d)) + 1) := by linarith
  rw [hq, pow_mul, add_comm]
  exact hp.trans (dvd_pow_add_one_of_odd_mul ⟨e / (2 * d), rfl⟩)

private lemma dvd_65537_of_mod32 {a : ℕ} (ha : a % 32 = 16) :
    65537 ∣ 1 + 2 ^ a := by
  have h : 65537 ∣ 2 ^ 16 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h ha

private lemma dvd_5_of_mod4 {e : ℕ} (he : e % 4 = 2) :
    5 ∣ 1 + 65537 ^ e := by
  have h : 5 ∣ 65537 ^ 2 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma dvd_17_of_mod8 {e : ℕ} (he : e % 8 = 4) :
    17 ∣ 1 + 65537 ^ e := by
  have h : 17 ∣ 65537 ^ 4 + 1 := by norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma dvd_257_of_mod16 {e : ℕ} (he : e % 16 = 8) :
    257 ∣ 1 + 65537 ^ e := by
  have h : 257 ∣ 65537 ^ 8 + 1 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]
    norm_num
  exact dvd_one_add_pow_of_mod h he

private lemma mod32_or_dvd64 {a : ℕ} (h16 : 16 ∣ a) (h64 : a % 64 ≠ 32) :
    a % 32 = 16 ∨ 64 ∣ a := by
  omega

private lemma ge80_of_ge64_mod32 {a : ℕ} (h64 : 64 ≤ a) (h32 : a % 32 = 16) : 80 ≤ a := by
  omega

private lemma dvd4_of_even_ne2 {e : ℕ} (he : Even e) (h2 : e % 4 ≠ 2) : 4 ∣ e := by
  obtain ⟨k, hk⟩ := he
  omega

private lemma mod8_of_dvd4_not8 {e : ℕ} (h4 : 4 ∣ e) (h8 : ¬ 8 ∣ e) : e % 8 = 4 := by
  omega

private lemma mod16_of_dvd8_not16 {e : ℕ} (h8 : 8 ∣ e) (h16 : ¬ 16 ∣ e) : e % 16 = 8 := by
  omega

private lemma eq_one_of_ge1_not_ge2 {k : ℕ} (h1 : 1 ≤ k) (h2 : ¬ 2 ≤ k) : k = 1 := by
  omega

private lemma fermat_decomp_of_dvd64 {a : ℕ} (h64 : 64 ∣ a) (ha : 64 ≤ a) :
    ∃ t : ℕ, 6 ≤ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1 := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨t, u, hu, htu⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have ht6 : 6 ≤ t := by
    by_contra hlt
    push Not at hlt
    have hd : 2 ^ 6 ∣ 2 ^ t * u := by simpa [htu] using h64
    have hcop : Nat.Coprime (2 ^ 6) u := (Nat.coprime_two_left.mpr hu).pow_left 6
    have hd2 : 2 ^ 6 ∣ 2 ^ t := by
      rw [mul_comm] at hd
      exact hcop.dvd_of_dvd_mul_left hd
    have hle : 2 ^ 6 ≤ 2 ^ t := Nat.le_of_dvd (by positivity) hd2
    have : 6 ≤ t := (Nat.pow_le_pow_iff_right (by norm_num)).mp hle
    omega
  refine ⟨t, ht6, ?_⟩
  rw [htu, pow_mul]
  exact dvd_pow_add_one_of_odd_mul hu

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S → 16 ∣ n.factorization 65537 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    (∃ t : ℕ, 6 ≤ t ∧ 2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 hm64 hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 => ?_⟩
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect h).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hresS := hres S (Finset.Subset.refl S) hNS hadm2
  rcases mod32_or_dvd64 h16 h64 with hmod32 | h64dvd
  · have hm80 : 80 ≤ padicValNat 2 n := ge80_of_ge64_mod32 hm64 hmod32
    have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm64)
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hd_2a : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hprod, ← hfac2]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have h65537_2n : 65537 ∣ 2 * n := (dvd_65537_of_mod32 hmod32).trans hd_2a
    have h65537_n : 65537 ∣ n := (by norm_num : Nat.Coprime 65537 2).dvd_of_dvd_mul_left h65537_2n
    have hp65537 : Nat.Prime 65537 := by norm_num
    have h65537_sq : 65537 ^ 2 ∣ n := by
      by_contra hnsq
      rcases hgap1 65537 hp65537 h65537_n hnsq (by norm_num) with
        e | e | e | e | e | e | e | e | e | e | e <;> norm_num at e
    have h65537_S : 65537 ∈ S := (hS 65537).mpr ⟨hp65537, by norm_num, h65537_sq⟩
    have heven : Even (n.factorization 65537) := hresS.2 65537 h65537_S (by norm_num)
    have h65537_mem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp65537, h65537_n, hn0⟩
    have h19_mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩
    have h19_fac : n.factorization 19 = 1 := by
      have hge1 : 1 ≤ n.factorization 19 :=
        (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h19
      have hlt2 : ¬ 2 ≤ n.factorization 19 := by
        intro h2le
        have hsq19 : 19 ^ 2 ∣ n :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn0).mpr h2le
        have h19S : 19 ∈ S := (hS 19).mpr ⟨by norm_num, by norm_num, hsq19⟩
        exact absurd (hge 19 h19S) (by norm_num)
      exact eq_one_of_ge1_not_ge2 hge1 hlt2
    have hd_pair : (1 + 19 ^ n.factorization 19) * (1 + 65537 ^ n.factorization 65537) ∣ 2 * n := by
      rw [← hprod]
      have hsub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h19_mem
        · exact h65537_mem
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
      rw [Finset.prod_pair (by norm_num : (19 : ℕ) ≠ 65537)] at hd
      exact hd
    have hd_65537 : 1 + 65537 ^ n.factorization 65537 ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h65537_mem
    have hnot5 : ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
      intro hd5
      have h5_19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [h19_fac]; norm_num
      have h25_2n : 5 ^ 2 ∣ 2 * n := by
        rw [sq]
        exact (mul_dvd_mul h5_19 hd5).trans hd_pair
      have h25_n : 5 ^ 2 ∣ n := (by norm_num : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h25_2n
      have h5S : 5 ∈ S := (hS 5).mpr ⟨by norm_num, by norm_num, h25_n⟩
      exact absurd (hge 5 h5S) (by norm_num)
    have h4e : 4 ∣ n.factorization 65537 :=
      dvd4_of_even_ne2 heven (fun h2e => hnot5 (dvd_5_of_mod4 h2e))
    have h8e : 8 ∣ n.factorization 65537 := by
      by_contra hnot8
      have h17_2n : 17 ∣ 2 * n := (dvd_17_of_mod8 (mod8_of_dvd4_not8 h4e hnot8)).trans hd_65537
      have h17_n : 17 ∣ n := (by norm_num : Nat.Coprime 17 2).dvd_of_dvd_mul_left h17_2n
      have h17_nsq : ¬ 17 ^ 2 ∣ n := fun hsq17 =>
        absurd (hge 17 ((hS 17).mpr ⟨by norm_num, by norm_num, hsq17⟩)) (by norm_num)
      rcases hgap1 17 (by norm_num) h17_n h17_nsq (by norm_num) with
        e | e | e | e | e | e | e | e | e | e | e <;> norm_num at e
    have h16e : 16 ∣ n.factorization 65537 := by
      by_contra hnot16
      have h257_2n : 257 ∣ 2 * n := (dvd_257_of_mod16 (mod16_of_dvd8_not16 h8e hnot16)).trans hd_65537
      have h257_n : 257 ∣ n := (by norm_num : Nat.Coprime 257 2).dvd_of_dvd_mul_left h257_2n
      have h257_nsq : ¬ 257 ^ 2 ∣ n := fun hsq257 =>
        absurd (hge 257 ((hS 257).mpr ⟨by norm_num, by norm_num, hsq257⟩)) (by norm_num)
      rcases hgap1 257 (by norm_num) h257_n h257_nsq (by norm_num) with
        e | e | e | e | e | e | e | e | e | e | e <;> norm_num at e
    exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h31 h223 h607 h3967 hm80
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 hmod32 h65537_S h16e).trans
      (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h64dvd h31 h223 h607 h3967 hm64
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1
      (fermat_decomp_of_dvd64 h64dvd hm64)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
