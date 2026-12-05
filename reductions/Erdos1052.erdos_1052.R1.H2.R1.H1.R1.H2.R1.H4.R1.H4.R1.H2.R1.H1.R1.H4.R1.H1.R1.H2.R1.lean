import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2
-- Credit: @rudyschnare-tech
--
-- Here 17 is the only repeated odd prime, e = v_17(n) is a multiple of 32, and 5 divides n.
-- 3-ledger: the simple prime 5 = 2 mod 3 puts 3 into its unitary factor 1 + 5, so no other simple
-- prime r = 2 mod 3 can divide n (it would give 9 | (1 + 5) (1 + r) | 2n, and 3 would be repeated).
-- If v_2(e) = k then 17^(2^k) + 1 divides 1 + 17^e, a unitary factor of 2n. This kills
-- v_2(e) = 5 (via 1409 | 17^32+1, 2 mod 3), v_2(e) = 6 (via 138497 | 17^64+1, 2 mod 3), v_2(e) = 7 (via 3329 | 17^128+1, 2 mod 3), v_2(e) = 8 (via 416420137483480695801857 | 17^256+1, 2 mod 3). A divisor = 2 mod 3 (odd, prime to 5 and 17) has a prime factor r = 2 mod 3 dividing n.
-- What is left splits into H1 (v_2(e) = 9) and H2 (1024 | e).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

theorem ud_one_add_dvd {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) :
    1 + z ^ n.factorization z ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hz

theorem ud_pow_add_one_dvd {n z K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hK : n.factorization z % (2 * K) = K) : z ^ K + 1 ∣ 2 * n := by
  have hdm := Nat.div_add_mod (n.factorization z) (2 * K)
  rw [hK] at hdm
  have he : n.factorization z = K * (2 * (n.factorization z / (2 * K)) + 1) := by
    nth_rewrite 1 [← hdm]
    ring
  have hodd : Odd (2 * (n.factorization z / (2 * K)) + 1) := odd_two_mul_add_one _
  have h := hodd.nat_add_dvd_pow_add_pow (z ^ K) 1
  rw [one_pow, ← pow_mul, ← he, add_comm (z ^ n.factorization z) 1] at h
  exact h.trans (ud_one_add_dvd hn hz)

-- The 3-ledger: with a = 2 mod 4, 5 | 2^a + 1 and 1 + 5 = 6 is the only unitary factor that 3
-- divides, so no simple prime r = 2 mod 3 can divide n.
theorem ledger3_kill {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (ha : padicValNat 2 n % 4 = 2) (hd : d ∣ 2 * n) (hd3 : d % 3 = 2) (hd2 : d % 2 = 1)
    (hd5 : ¬ 5 ∣ d) (hdz : ¬ z ∣ d) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨r, hr, hrd, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d hd3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hrd.trans hd)
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact hd5 hrd
  have hrz : r ≠ z := by
    rintro rfl
    exact hdz hrd
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h5a : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have h2d : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    have := ud_one_add_dvd hn h2mem
    rwa [hfa] at this
  have h2d' : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [add_comm]
    exact h2d
  have h5n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5a.trans h2d')
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hv5 : n.factorization 5 = 1 := hsimple 5 h5mem (by norm_num) (fun h => hz5 h.symm)
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({5, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h5mem
    · exact hrmem
  have hpd : (1 + 5 ^ n.factorization 5) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hr5), hprod] at h
    exact h
  rw [hv5, hvr, pow_one, pow_one] at hpd
  have h3r : 3 ∣ 1 + r := by omega
  have h9 : 3 * 3 ∣ (1 + 5) * (1 + r) := Nat.mul_dvd_mul (by norm_num) h3r
  have h9n : 3 ^ 2 ∣ n := by
    have h := h9.trans hpd
    rw [show 3 * 3 = 3 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz3 ((hS 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩).symm

-- The 5-ledger: with a = 2 mod 4, 5 | 2^a + 1, so a simple prime r = 4 mod 5 would put 5^2 into
-- (1 + 2^a) (1 + r), a divisor of 2n, and 5 would be repeated.
theorem ledger5_kill {n z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz5 : z ≠ 5)
    (ha : padicValNat 2 n % 4 = 2) (hr : r.Prime) (hrd : r ∣ 2 * n) (hr5 : r % 5 = 4)
    (hrz : r ≠ z) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hrd
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h5a : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({2, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2mem
    · exact hrmem
  have hpd : (1 + 2 ^ n.factorization 2) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hr2), hprod] at h
    exact h
  rw [hfa, hvr, pow_one] at hpd
  have h5r : 5 ∣ 1 + r := by omega
  have h5a' : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact h5a
  have h25 : 5 * 5 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + r) := Nat.mul_dvd_mul h5a' h5r
  have h25n : 5 ^ 2 ∣ n := by
    have h := h25.trans hpd
    rw [show 5 * 5 = 5 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz5 ((hS 5).mp ⟨by norm_num, by norm_num, h25n⟩).symm


-- The 3-ledger with a known supplier: a simple prime s = 2 mod 3 of n puts 3 into its unitary factor
-- 1 + s, so a second simple prime r = 2 mod 3 would give 9 | (1 + s) (1 + r) | 2n.
theorem ledger3s_kill {n z s d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz3 : z ≠ 3) (hs : s.Prime) (hs2 : s ≠ 2)
    (hs3 : s % 3 = 2) (hsn : s ∣ n) (hsz : s ≠ z) (hd : d ∣ 2 * n) (hd3 : d % 3 = 2)
    (hd2 : d % 2 = 1) (hds : ¬ s ∣ d) (hdz : ¬ z ∣ d) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨r, hr, hrd, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d hd3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hrd.trans hd)
  have hrs : r ≠ s := by
    rintro rfl
    exact hds hrd
  have hrz : r ≠ z := by
    rintro rfl
    exact hdz hrd
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hsmem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs, hsn, hn0⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hvs : n.factorization s = 1 := hsimple s hsmem hs2 hsz
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({s, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hsmem
    · exact hrmem
  have hpd : (1 + s ^ n.factorization s) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hrs), hprod] at h
    exact h
  rw [hvs, hvr, pow_one, pow_one] at hpd
  have h3s : 3 ∣ 1 + s := by omega
  have h3r : 3 ∣ 1 + r := by omega
  have h9 : 3 * 3 ∣ (1 + s) * (1 + r) := Nat.mul_dvd_mul h3s h3r
  have h9n : 3 ^ 2 ∣ n := by
    have h := h9.trans hpd
    rw [show 3 * 3 = 3 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz3 ((hS 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩).symm

set_option maxRecDepth 100000 in
theorem split_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) (he : n.factorization 17 % 32 = 0)
    (hsn : 5 ∣ n) :
    (n.factorization 17 % 1024 = 512) ∨
      n.factorization 17 % 1024 = 0 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨hzn, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzmem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  have h64 : n.factorization 17 % 64 = 0 := by
    by_contra hne
    have hK : n.factorization 17 % (2 * 32) = 32 := by
      clear * - he hne
      omega
    have hd := (show 1409 ∣ 17 ^ 32 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3s_kill hn hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsn (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h128 : n.factorization 17 % 128 = 0 := by
    by_contra hne
    have hK : n.factorization 17 % (2 * 64) = 64 := by
      clear * - h64 hne
      omega
    have hd := (show 138497 ∣ 17 ^ 64 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3s_kill hn hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsn (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h256 : n.factorization 17 % 256 = 0 := by
    by_contra hne
    have hK : n.factorization 17 % (2 * 128) = 128 := by
      clear * - h128 hne
      omega
    have hd := (show 3329 ∣ 17 ^ 128 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3s_kill hn hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsn (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h512 : n.factorization 17 % 512 = 0 := by
    by_contra hne
    have hK : n.factorization 17 % (2 * 256) = 256 := by
      clear * - h256 hne
      omega
    have hd := (show 416420137483480695801857 ∣ 17 ^ 256 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3s_kill hn hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsn (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hc : n.factorization 17 % 1024 = 512
  · left
    exact hc
  · right
    clear * - h512 hc
    omega

-- the case v_2(v_17(n)) = 9.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 1024 = 512 →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n % 6 ≠ 3 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n →
    ¬ 11 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 3 ∣ p + 1 → p = 5 ∨ p = 2) →
    (∃ C ∈ ([{7, 13, 67}, {7, 13, 79}, {7, 13, 103}, {7, 13, 127}, {7, 19, 31}, {7, 19, 37}, {7, 19, 67}, {7, 31, 61}, {7, 31, 67}] : List (Finset ℕ)), ∀ p ∈ C, p ∣ n) →
    padicValNat 2 n ≤ A

-- the case 1024 | v_17(n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 1024 = 0 →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n % 6 ≠ 3 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n →
    ¬ 11 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 3 ∣ p + 1 → p = 5 ∨ p = 2) →
    (∃ C ∈ ([{7, 13, 67}, {7, 13, 79}, {7, 13, 103}, {7, 13, 127}, {7, 19, 31}, {7, 19, 37}, {7, 19, 67}, {7, 31, 61}, {7, 31, 67}] : List (Finset ℕ)), ∀ p ∈ C, p ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS he h3 h4 h5 h6 h7 h8 h9 h10
  rcases split_two_adic hn hS he h7 with hc | hc
  · exact le_trans (hA1 n hn hS hc h3 h4 h5 h6 h7 h8 h9 h10) (le_max_left _ _)
  · exact le_trans (hA2 n hn hS hc h3 h4 h5 h6 h7 h8 h9 h10) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
