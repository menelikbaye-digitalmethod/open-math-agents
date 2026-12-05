import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
Reduction of the branch where 3 is the sole repeated odd prime of a unitary perfect number n,
n.factorization 3 = 19, and 2^20 divides a = padicValNat 2 n.

Proved without hypotheses:
  1. The ten primes 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917 divide n (from
     1 + 3^19 = 4 times 2851 times 101917), with source saturation: none of them divides q + 1
     for any other simple odd prime q of n.
  2. The Fermat levels 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32 are excluded by explicit
     Keller factors and forcing chains (these chains do not depend on the exponent of 3).
  3. In the class 2^33 dividing a, the ten higher levels 36, 38, 39, 52, 55, 58, 73, 77, 81, 117
     are excluded; levels 52 and 117 now collide with the forced source 2851 of 31.
  4. Writing a = 2^t u with u odd, a prime factor R of the Fermat number F t with R = 2 mod 3
     divides n and 2^a + 1 and satisfies R at least 2^(t+2) + 1; since the ten forced primes use
     five factors of 3 and R uses at least one more, the remaining simple primes carry a total
     3-adic weight of at most 13.
The surviving classes are t = 20 (H1), t = 24 (H2) and 2^33 dividing a (H3).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

-- H1: the two-power part of a is exactly 2^20.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    (∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
      ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 22 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
        (q + 1).factorization 3 ≤ 13) →
    padicValNat 2 n ≤ A

-- H2: the two-power part of a is exactly 2^24.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    padicValNat 2 n % 2 ^ 25 = 2 ^ 24 →
    (∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
      ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 26 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
        (q + 1).factorization 3 ≤ 13) →
    padicValNat 2 n ≤ A

-- H3: 2^33 divides a, with ten higher Fermat levels excluded.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    2 ^ 33 ∣ padicValNat 2 n → 0 < padicValNat 2 n →
    (∀ k ∈ ({36, 38, 39, 52, 55, 58, 73, 77, 81, 117} : Finset ℕ),
      padicValNat 2 n % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (∀ q ∈ ((n.primeFactors.erase 2).erase 3) \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
      ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ 35 + 1 ≤ R ∧
      R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
        (q + 1).factorization 3 ≤ 13) →
    padicValNat 2 n ≤ A

-- Section 1. Fermat levels 21 to 32 (chains independent of the exponent of 3).

theorem prime_10487 : Nat.Prime 10487 := by
  refine lucas_primality 10487 (5 : ZMod 10487) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 10487 - 1 = [2^1, 7^2, 107^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 107 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_81281 : Nat.Prime 81281 := by
  refine lucas_primality 81281 (3 : ZMod 81281) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 81281 - 1 = [2^7, 5^1, 127^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27647 : Nat.Prime 27647 := by
  refine lucas_primality 27647 (5 : ZMod 27647) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27647 - 1 = [2^1, 23^1, 601^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 601 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_165883 : Nat.Prime 165883 := by
  refine lucas_primality 165883 (2 : ZMod 165883) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 165883 - 1 = [2^1, 3^1, 27647^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 27647 := (Nat.prime_dvd_prime_iff_eq hq prime_27647).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_30091 : Nat.Prime 30091 := by
  refine lucas_primality 30091 (21 : ZMod 30091) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 30091 - 1 = [2^1, 3^1, 5^1, 17^1, 59^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_662003 : Nat.Prime 662003 := by
  refine lucas_primality 662003 (2 : ZMod 662003) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 662003 - 1 = [2^1, 11^1, 30091^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 30091 := (Nat.prime_dvd_prime_iff_eq hq prime_30091).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3972019 : Nat.Prime 3972019 := by
  refine lucas_primality 3972019 (2 : ZMod 3972019) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3972019 - 1 = [2^1, 3^1, 662003^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 662003 := (Nat.prime_dvd_prime_iff_eq hq prime_662003).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_16149761 : Nat.Prime 16149761 := by
  refine lucas_primality 16149761 (6 : ZMod 16149761) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 16149761 - 1 = [2^8, 5^1, 11^1, 31^1, 37^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_26114321 : Nat.Prime 26114321 := by
  refine lucas_primality 26114321 (3 : ZMod 26114321) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 26114321 - 1 = [2^4, 5^1, 197^1, 1657^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 197 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1657 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_291271 : Nat.Prime 291271 := by
  refine lucas_primality 291271 (15 : ZMod 291271) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 291271 - 1 = [2^1, 3^1, 5^1, 7^1, 19^1, 73^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3495253 : Nat.Prime 3495253 := by
  refine lucas_primality 3495253 (2 : ZMod 3495253) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3495253 - 1 = [2^2, 3^1, 291271^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 291271 := (Nat.prime_dvd_prime_iff_eq hq prime_291271).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_13981013 : Nat.Prime 13981013 := by
  refine lucas_primality 13981013 (2 : ZMod 13981013) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 13981013 - 1 = [2^2, 3495253^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3495253 := (Nat.prime_dvd_prime_iff_eq hq prime_3495253).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 (2 : ZMod 27962027) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27962027 - 1 = [2^1, 13981013^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13981013 := (Nat.prime_dvd_prime_iff_eq hq prime_13981013).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 167772161 - 1 = [2^25, 5^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1685033089 : Nat.Prime 1685033089 := by
  refine lucas_primality 1685033089 (14 : ZMod 1685033089) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1685033089 - 1 = [2^7, 3^1, 19^1, 41^1, 43^1, 131^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_22807 : Nat.Prime 22807 := by
  refine lucas_primality 22807 (3 : ZMod 22807) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 22807 - 1 = [2^1, 3^2, 7^1, 181^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4789471 : Nat.Prime 4789471 := by
  refine lucas_primality 4789471 (6 : ZMod 4789471) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4789471 - 1 = [2^1, 3^1, 5^1, 7^1, 22807^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 22807 := (Nat.prime_dvd_prime_iff_eq hq prime_22807).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2404314443 : Nat.Prime 2404314443 := by
  refine lucas_primality 2404314443 (2 : ZMod 2404314443) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2404314443 - 1 = [2^1, 251^1, 4789471^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 251 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 4789471 := (Nat.prime_dvd_prime_iff_eq hq prime_4789471).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_14425886659 : Nat.Prime 14425886659 := by
  refine lucas_primality 14425886659 (2 : ZMod 14425886659) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 14425886659 - 1 = [2^1, 3^1, 2404314443^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2404314443 := (Nat.prime_dvd_prime_iff_eq hq prime_2404314443).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_28851773317 : Nat.Prime 28851773317 := by
  refine lucas_primality 28851773317 (5 : ZMod 28851773317) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 28851773317 - 1 = [2^2, 3^1, 2404314443^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2404314443 := (Nat.prime_dvd_prime_iff_eq hq prime_2404314443).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  refine lucas_primality 4485296422913 (3 : ZMod 4485296422913) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4485296422913 - 1 = [2^23, 503^1, 1063^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 503 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1063 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  refine lucas_primality 12704513261569 (11 : ZMod 12704513261569) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 12704513261569 - 1 = [2^33, 3^1, 17^1, 29^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_27536591 : Nat.Prime 27536591 := by
  refine lucas_primality 27536591 (11 : ZMod 27536591) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 27536591 - 1 = [2^1, 5^1, 431^1, 6389^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 431 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 6389 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  refine lucas_primality 12810187352747 (2 : ZMod 12810187352747) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 12810187352747 - 1 = [2^1, 7^2, 47^1, 101^1, 27536591^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 101 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 27536591 := (Nat.prime_dvd_prime_iff_eq hq prime_27536591).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  refine lucas_primality 25409026523137 (5 : ZMod 25409026523137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 25409026523137 - 1 = [2^34, 3^1, 17^1, 29^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_48413 : Nat.Prime 48413 := by
  refine lucas_primality 48413 (2 : ZMod 48413) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 48413 - 1 = [2^2, 7^2, 13^1, 19^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_25991531462657 : Nat.Prime 25991531462657 := by
  refine lucas_primality 25991531462657 (3 : ZMod 25991531462657) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 25991531462657 - 1 = [2^29, 48413^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 48413 := (Nat.prime_dvd_prime_iff_eq hq prime_48413).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  refine lucas_primality 76861124116481 (7 : ZMod 76861124116481) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 76861124116481 - 1 = [2^29, 5^1, 11^1, 19^1, 137^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_30941 : Nat.Prime 30941 := by
  refine lucas_primality 30941 (2 : ZMod 30941) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 30941 - 1 = [2^2, 5^1, 7^1, 13^1, 17^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_38222840587 : Nat.Prime 38222840587 := by
  refine lucas_primality 38222840587 (3 : ZMod 38222840587) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 38222840587 - 1 = [2^1, 3^1, 7^1, 67^1, 439^1, 30941^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 67 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 439 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 30941 := (Nat.prime_dvd_prime_iff_eq hq prime_30941).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  refine lucas_primality 133627050692153 (3 : ZMod 133627050692153) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 133627050692153 - 1 = [2^3, 19^1, 23^1, 38222840587^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 38222840587 := (Nat.prime_dvd_prime_iff_eq hq prime_38222840587).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  refine lucas_primality 151413703311361 (33 : ZMod 151413703311361) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 151413703311361 - 1 = [2^30, 3^1, 5^1, 7^1, 17^1, 79^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 79 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_640126220763137 : Nat.Prime 640126220763137 := by
  refine lucas_primality 640126220763137 (3 : ZMod 640126220763137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 640126220763137 - 1 = [2^32, 103^1, 1447^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 103 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1447 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  refine lucas_primality 2405286912458753 (3 : ZMod 2405286912458753) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2405286912458753 - 1 = [2^31, 7^1, 53^1, 3019^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3019 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_274069 : Nat.Prime 274069 := by
  refine lucas_primality 274069 (2 : ZMod 274069) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 274069 - 1 = [2^2, 3^2, 23^1, 331^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 331 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_9318347 : Nat.Prime 9318347 := by
  refine lucas_primality 9318347 (2 : ZMod 9318347) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 9318347 - 1 = [2^1, 17^1, 274069^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 274069 := (Nat.prime_dvd_prime_iff_eq hq prime_274069).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  refine lucas_primality 1766730974551267606529 (11 : ZMod 1766730974551267606529) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1766730974551267606529 - 1 = [2^36, 31^1, 89^1, 9318347^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 9318347 := (Nat.prime_dvd_prime_iff_eq hq prime_9318347).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_22433 : Nat.Prime 22433 := by
  refine lucas_primality 22433 (3 : ZMod 22433) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 22433 - 1 = [2^5, 701^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 701 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_314063 : Nat.Prime 314063 := by
  refine lucas_primality 314063 (5 : ZMod 314063) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 314063 - 1 = [2^1, 7^1, 22433^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 22433 := (Nat.prime_dvd_prime_iff_eq hq prime_22433).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_628127 : Nat.Prime 628127 := by
  refine lucas_primality 628127 (5 : ZMod 628127) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 628127 - 1 = [2^1, 314063^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 314063 := (Nat.prime_dvd_prime_iff_eq hq prime_314063).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_5736551 : Nat.Prime 5736551 := by
  refine lucas_primality 5736551 (7 : ZMod 5736551) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 5736551 - 1 = [2^1, 5^2, 31^1, 3701^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3701 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1009632977 : Nat.Prime 1009632977 := by
  refine lucas_primality 1009632977 (3 : ZMod 1009632977) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1009632977 - 1 = [2^4, 11^1, 5736551^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5736551 := (Nat.prime_dvd_prime_iff_eq hq prime_5736551).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_3352259691276003929527 : Nat.Prime 3352259691276003929527 := by
  refine lucas_primality 3352259691276003929527 (3 : ZMod 3352259691276003929527) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3352259691276003929527 - 1 = [2^1, 3^1, 7^1, 127^1, 991^1, 628127^1, 1009632977^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 991 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 628127 := (Nat.prime_dvd_prime_iff_eq hq prime_628127).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1009632977 := (Nat.prime_dvd_prime_iff_eq hq prime_1009632977).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_536699 : Nat.Prime 536699 := by
  refine lucas_primality 536699 (2 : ZMod 536699) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 536699 - 1 = [2^1, 149^1, 1801^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1801 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_140091319777 : Nat.Prime 140091319777 := by
  refine lucas_primality 140091319777 (10 : ZMod 140091319777) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 140091319777 - 1 = [2^5, 3^1, 2719^1, 536699^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2719 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 536699 := (Nat.prime_dvd_prime_iff_eq hq prime_536699).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  refine lucas_primality 46931635677864055013377 (5 : ZMod 46931635677864055013377) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 46931635677864055013377 - 1 = [2^33, 3^1, 13^1, 140091319777^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 140091319777 := (Nat.prime_dvd_prime_iff_eq hq prime_140091319777).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_2252461 : Nat.Prime 2252461 := by
  refine lucas_primality 2252461 (2 : ZMod 2252461) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2252461 - 1 = [2^2, 3^1, 5^1, 7^1, 31^1, 173^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_15377 : Nat.Prime 15377 := by
  refine lucas_primality 15377 (3 : ZMod 15377) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 15377 - 1 = [2^4, 31^2].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_57223 : Nat.Prime 57223 := by
  refine lucas_primality 57223 (3 : ZMod 57223) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 57223 - 1 = [2^1, 3^2, 11^1, 17^2].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_52795084261 : Nat.Prime 52795084261 := by
  refine lucas_primality 52795084261 (11 : ZMod 52795084261) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 52795084261 - 1 = [2^2, 3^1, 5^1, 15377^1, 57223^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 15377 := (Nat.prime_dvd_prime_iff_eq hq prime_15377).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 57223 := (Nat.prime_dvd_prime_iff_eq hq prime_57223).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_295319 : Nat.Prime 295319 := by
  refine lucas_primality 295319 (13 : ZMod 295319) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 295319 - 1 = [2^1, 149^1, 991^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 991 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_1045429261 : Nat.Prime 1045429261 := by
  refine lucas_primality 1045429261 (6 : ZMod 1045429261) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1045429261 - 1 = [2^2, 3^1, 5^1, 59^1, 295319^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 295319 := (Nat.prime_dvd_prime_iff_eq hq prime_295319).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  refine lucas_primality 64658705994591851009055774868504577 (3 : ZMod 64658705994591851009055774868504577) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 64658705994591851009055774868504577 - 1 = [2^24, 31^1, 2252461^1, 52795084261^1, 1045429261^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 2252461 := (Nat.prime_dvd_prime_iff_eq hq prime_2252461).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 52795084261 := (Nat.prime_dvd_prime_iff_eq hq prime_52795084261).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1045429261 := (Nat.prime_dvd_prime_iff_eq hq prime_1045429261).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem exclude_21 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 4485296422913 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g4485296422913 : 4485296422913 ∈ P := S2 4485296422913 prime_4485296422913 (by norm_num) (hnz (by norm_num)) seed
  have g10487 : 10487 ∈ P := S1 10487 prime_10487 (by norm_num) (hnz (by norm_num)) 4485296422913 g4485296422913 (by norm_num)
  have g81281 : 81281 ∈ P := S1 81281 prime_81281 (by norm_num) (hnz (by norm_num)) 4485296422913 g4485296422913 (by norm_num)
  exact (by norm_num : 10487 ≠ 81281) (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 10487 g10487 81281 g81281 (by norm_num) (by norm_num))

theorem exclude_22 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 64658705994591851009055774868504577 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g64658705994591851009055774868504577 : 64658705994591851009055774868504577 ∈ P := S2 64658705994591851009055774868504577 prime_64658705994591851009055774868504577 (by norm_num) (hnz (by norm_num)) seed
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 64658705994591851009055774868504577 g64658705994591851009055774868504577 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
  have g16149761 : 16149761 ∈ P := S1 16149761 prime_16149761 (by norm_num) (hnz (by norm_num)) 64658705994591851009055774868504577 g64658705994591851009055774868504577 (by norm_num)
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 16149761 g16149761 (by norm_num)
  exact (by norm_num : 19 ≠ 89) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (by norm_num) (by norm_num))

theorem exclude_23 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 167772161 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g167772161 : 167772161 ∈ P := S2 167772161 prime_167772161 (by norm_num) (hnz (by norm_num)) seed
  have g27962027 : 27962027 ∈ P := S1 27962027 prime_27962027 (by norm_num) (hnz (by norm_num)) 167772161 g167772161 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 27962027 g27962027 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g7541 : 7541 ∈ P := S1 7541 (by norm_num) (by norm_num) (hnz (by norm_num)) 27962027 g27962027 (by norm_num)
  have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 7541 g7541 (by norm_num)
  exact (by norm_num : 13 ≠ 419) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 419 g419 (by norm_num) (by norm_num))

theorem exclude_25 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 25991531462657 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g25991531462657 : 25991531462657 ∈ P := S2 25991531462657 prime_25991531462657 (by norm_num) (hnz (by norm_num)) seed
  have g26114321 : 26114321 ∈ P := S1 26114321 prime_26114321 (by norm_num) (hnz (by norm_num)) 25991531462657 g25991531462657 (by norm_num)
  have g165883 : 165883 ∈ P := S1 165883 prime_165883 (by norm_num) (hnz (by norm_num)) 25991531462657 g25991531462657 (by norm_num)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 165883 g165883 (by norm_num)
  exact (by norm_num : 26114321 ≠ 113) (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 26114321 g26114321 113 g113 (by norm_num) (by norm_num))

theorem exclude_26 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 76861124116481 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g76861124116481 : 76861124116481 ∈ P := S2 76861124116481 prime_76861124116481 (by norm_num) (hnz (by norm_num)) seed
  have g12810187352747 : 12810187352747 ∈ P := S1 12810187352747 prime_12810187352747 (by norm_num) (hnz (by norm_num)) 76861124116481 g76861124116481 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 12810187352747 g12810187352747 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  have g28851773317 : 28851773317 ∈ P := S1 28851773317 prime_28851773317 (by norm_num) (hnz (by norm_num)) 12810187352747 g12810187352747 (by norm_num)
  have g14425886659 : 14425886659 ∈ P := S1 14425886659 prime_14425886659 (by norm_num) (hnz (by norm_num)) 28851773317 g28851773317 (by norm_num)
  exact (by norm_num : 19 ≠ 14425886659) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 14425886659 g14425886659 (by norm_num) (by norm_num))

theorem exclude_27 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 151413703311361 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g151413703311361 : 151413703311361 ∈ P := S2 151413703311361 prime_151413703311361 (by norm_num) (hnz (by norm_num)) seed
  have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 151413703311361 g151413703311361 (by norm_num)
  have g1685033089 : 1685033089 ∈ P := S1 1685033089 prime_1685033089 (by norm_num) (hnz (by norm_num)) 151413703311361 g151413703311361 (by norm_num)
  exact (by norm_num : 179 ≠ 1685033089) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 1685033089 g1685033089 (by norm_num) (by norm_num))

theorem exclude_28 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 1766730974551267606529 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g1766730974551267606529 : 1766730974551267606529 ∈ P := S2 1766730974551267606529 prime_1766730974551267606529 (by norm_num) (hnz (by norm_num)) seed
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766730974551267606529 g1766730974551267606529 (by norm_num)
  exact (by norm_num : 1766730974551267606529 ≠ 139) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1766730974551267606529 g1766730974551267606529 139 g139 (by norm_num) (by norm_num))

theorem exclude_29 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 2405286912458753 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g2405286912458753 : 2405286912458753 ∈ P := S2 2405286912458753 prime_2405286912458753 (by norm_num) (hnz (by norm_num)) seed
  have g133627050692153 : 133627050692153 ∈ P := S1 133627050692153 prime_133627050692153 (by norm_num) (hnz (by norm_num)) 2405286912458753 g2405286912458753 (by norm_num)
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 133627050692153 g133627050692153 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

theorem exclude_30 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 640126220763137 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g640126220763137 : 640126220763137 ∈ P := S2 640126220763137 prime_640126220763137 (by norm_num) (hnz (by norm_num)) seed
  have g3972019 : 3972019 ∈ P := S1 3972019 prime_3972019 (by norm_num) (hnz (by norm_num)) 640126220763137 g640126220763137 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 640126220763137 g640126220763137 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  exact (by norm_num : 3972019 ≠ 19) (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3972019 g3972019 19 g19 (by norm_num) (by norm_num))

theorem exclude_31 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 46931635677864055013377 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g46931635677864055013377 : 46931635677864055013377 ∈ P := S2 46931635677864055013377 prime_46931635677864055013377 (by norm_num) (hnz (by norm_num)) seed
  have g3352259691276003929527 : 3352259691276003929527 ∈ P := S1 3352259691276003929527 prime_3352259691276003929527 (by norm_num) (hnz (by norm_num)) 46931635677864055013377 g46931635677864055013377 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3352259691276003929527 g3352259691276003929527 (by norm_num)
  exact (by norm_num : 46931635677864055013377 ≠ 41) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 46931635677864055013377 g46931635677864055013377 41 g41 (by norm_num) (by norm_num))

theorem exclude_32 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p)
    (seed : 25409026523137 ∣ 2^m+1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^e → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    have eq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)
    simp [eq]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  have g25409026523137 : 25409026523137 ∈ P := S2 25409026523137 prime_25409026523137 (by norm_num) (hnz (by norm_num)) seed
  have g12704513261569 : 12704513261569 ∈ P := S1 12704513261569 prime_12704513261569 (by norm_num) (hnz (by norm_num)) 25409026523137 g25409026523137 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12704513261569 g12704513261569 (by norm_num)
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 12704513261569 g12704513261569 (by norm_num)
  exact (by norm_num : 13 ≠ 167) (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 167 g167 (by norm_num) (by norm_num))

theorem odd_multiple {d m : ℕ} (h : m % (2*d) = d) :
    2^d+1 ∣ 2^m+1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = d*(2*t+1) := ⟨m/(2*d), by
    have hdiv := Nat.div_add_mod m (2*d)
    rw [h] at hdiv
    nlinarith [hdiv]⟩
  simpa [← pow_mul] using (show Odd (2*t+1) from ⟨t,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

theorem iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

theorem dvd_of_iter (p n : ℕ)
    (h : (fun r => r ^ 2 % p)^[n] (2 % p) + 1 = p) :
    p ∣ 2 ^ (2 ^ n) + 1 := by
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ n)) p
  refine ⟨2 ^ (2 ^ n) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

theorem excluded_levels {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1) * (1+3^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * 3^e * ∏ p ∈ P, p) :
    ∀ level ∈ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ), m % (2 * 2^level) ≠ 2^level := by
  intro level mem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply exclude_21 hP E
    have divisor : 4485296422913 ∣ 2 ^ (2^21) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_22 hP E
    have divisor : 64658705994591851009055774868504577 ∣ 2 ^ (2^22) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_23 hP E
    have divisor : 167772161 ∣ 2 ^ (2^23) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_25 hP E
    have divisor : 25991531462657 ∣ 2 ^ (2^25) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_26 hP E
    have divisor : 76861124116481 ∣ 2 ^ (2^26) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_27 hP E
    have divisor : 151413703311361 ∣ 2 ^ (2^27) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_28 hP E
    have divisor : 1766730974551267606529 ∣ 2 ^ (2^28) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_29 hP E
    have divisor : 2405286912458753 ∣ 2 ^ (2^29) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_30 hP E
    have divisor : 640126220763137 ∣ 2 ^ (2^30) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_31 hP E
    have divisor : 46931635677864055013377 ∣ 2 ^ (2^31) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)
  · apply exclude_32 hP E
    have divisor : 25409026523137 ∣ 2 ^ (2^32) + 1 :=
      dvd_of_iter _ _ (by decide +kernel)
    exact divisor.trans (odd_multiple h)

theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine lucas_primality 6597069766657 (5 : ZMod 6597069766657) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_74201307460556292097 : Nat.Prime 74201307460556292097 := by
  refine lucas_primality 74201307460556292097 (5 : ZMod 74201307460556292097) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 74201307460556292097 - 1 = [2 ^ 54, 3 ^ 1, 1373 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 1373 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  refine lucas_primality 4179340454199820289 (3 : ZMod 4179340454199820289) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 4179340454199820289 - 1 = [2 ^ 57, 29 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  refine lucas_primality 219055085875300925441 (3 : ZMod 219055085875300925441) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 219055085875300925441 - 1 = [2 ^ 61, 5 ^ 1, 19 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  refine lucas_primality 188894659314785808547841 (3 : ZMod 188894659314785808547841) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 188894659314785808547841 - 1 = [2 ^ 75, 5 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  refine lucas_primality 256896736668108699625062401 (3 : ZMod 256896736668108699625062401) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 256896736668108699625062401 - 1 = [2 ^ 79, 5 ^ 2, 17 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 := by
  refine lucas_primality 5241902353849032101525979137 (3 : ZMod 5241902353849032101525979137) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 5241902353849032101525979137 - 1 = [2 ^ 84, 271 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 271 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

theorem prime_9304595970494411110326649421962412033 : Nat.Prime 9304595970494411110326649421962412033 := by
  refine lucas_primality 9304595970494411110326649421962412033 (3 : ZMod 9304595970494411110326649421962412033) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 9304595970494411110326649421962412033 - 1 = [2 ^ 120, 7 ^ 1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide


-- Section 2. Higher Fermat levels for exponent 19.

theorem hK_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
  prime_dvd_prime_pow (by norm_num)

theorem not_mem_three {c : ℕ} (h : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
  fun h' => h (Finset.mem_singleton.mp h')

theorem exclude_36 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 2748779069441 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 2748779069441 ∈ P := S2 2748779069441 prime_2748779069441 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 1847 ∈ P := S1 1847 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2748779069441 gp (by norm_num)
  exact (by norm_num : 2748779069441 ≠ 1847) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2748779069441 gp 1847 g1 (by norm_num) (by norm_num))

theorem exclude_38 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 6597069766657 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 6597069766657 ∈ P := S2 6597069766657 prime_6597069766657 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 10243 ∈ P := S1 10243 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 6597069766657 gp (by norm_num)
  have g2 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 10243 g1 (by norm_num)
  exact (by norm_num : 6597069766657 ≠ 13) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 6597069766657 gp 13 g2 (by norm_num) (by norm_num))

theorem exclude_39 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 46179488366593 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 46179488366593 ∈ P := S2 46179488366593 prime_46179488366593 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 46179488366593 gp (by norm_num)
  exact (by norm_num : 46179488366593 ≠ 263) (S3 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 46179488366593 gp 263 g1 (by norm_num) (by norm_num))

theorem exclude_52 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 74201307460556292097 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 74201307460556292097 ∈ P := S2 74201307460556292097 prime_74201307460556292097 (by norm_num) (not_mem_three (by norm_num)) seed
  have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  exact (by norm_num : 2851 ≠ 74201307460556292097) (S3 31 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2851 g2851 74201307460556292097 gp (by norm_num) (by norm_num))

theorem exclude_55 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 4179340454199820289 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 4179340454199820289 ∈ P := S2 4179340454199820289 prime_4179340454199820289 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 11299 ∈ P := S1 11299 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 4179340454199820289 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 11299 g1 (by norm_num)

theorem exclude_58 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 219055085875300925441 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 219055085875300925441 ∈ P := S2 219055085875300925441 prime_219055085875300925441 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 1667 ∈ P := S1 1667 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 219055085875300925441 gp (by norm_num)
  exact (by norm_num : 219055085875300925441 ≠ 1667) (S3 139 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 219055085875300925441 gp 1667 g1 (by norm_num) (by norm_num))

theorem exclude_73 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 188894659314785808547841 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK_three E
  have gp : 188894659314785808547841 ∈ P := S2 188894659314785808547841 prime_188894659314785808547841 (by norm_num) (not_mem_three (by norm_num)) seed
  exact S6 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 188894659314785808547841 gp (by norm_num)

theorem exclude_77 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 256896736668108699625062401 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP hK_three E
  have gp : 256896736668108699625062401 ∈ P := S2 256896736668108699625062401 prime_256896736668108699625062401 (by norm_num) (not_mem_three (by norm_num)) seed
  exact S6 11 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 256896736668108699625062401 gp (by norm_num)

theorem exclude_81 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 5241902353849032101525979137 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 5241902353849032101525979137 ∈ P := S2 5241902353849032101525979137 prime_5241902353849032101525979137 (by norm_num) (not_mem_three (by norm_num)) seed
  have g1 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5241902353849032101525979137 gp (by norm_num)
  exact (by norm_num : 5241902353849032101525979137 ≠ 13) (S3 7 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 5241902353849032101525979137 gp 13 g1 (by norm_num) (by norm_num))

theorem exclude_117 {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q)
    (seed : 9304595970494411110326649421962412033 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP hK_three E
  have gp : 9304595970494411110326649421962412033 ∈ P := S2 9304595970494411110326649421962412033 prime_9304595970494411110326649421962412033 (by norm_num) (not_mem_three (by norm_num)) seed
  have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) (by norm_num)
  have g1 : 767783 ∈ P := S1 767783 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 9304595970494411110326649421962412033 gp (by norm_num)
  have g2 : 31991 ∈ P := S1 31991 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 767783 g1 (by norm_num)
  exact (by norm_num : 2851 ≠ 31991) (S3 31 (by norm_num) (by norm_num) (not_mem_three (by norm_num)) 2851 g2851 31991 g2 (by norm_num) (by norm_num))

theorem excluded_high_levels {m : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ q ∈ P, (q + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ q ∈ P, q) :
    ∀ k ∈ ({36, 38, 39, 52, 55, 58, 73, 77, 81, 117} : Finset ℕ), m % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro k hk hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_36 hP E ((dvd_of_iter 2748779069441 36 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_38 hP E ((dvd_of_iter 6597069766657 38 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_39 hP E ((dvd_of_iter 46179488366593 39 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_52 hP E ((dvd_of_iter 74201307460556292097 52 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_55 hP E ((dvd_of_iter 4179340454199820289 55 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_58 hP E ((dvd_of_iter 219055085875300925441 58 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_73 hP E ((dvd_of_iter 188894659314785808547841 73 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_77 hP E ((dvd_of_iter 256896736668108699625062401 77 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_81 hP E ((dvd_of_iter 5241902353849032101525979137 81 (by decide +kernel)).trans (odd_multiple hmod))
  · exact exclude_117 hP E ((dvd_of_iter 9304595970494411110326649421962412033 117 (by decide +kernel)).trans (odd_multiple hmod))

-- Section 2. Root prime R >= 2^34 + 1 and 3-adic budget bounds.

-- Section 3. Forced primes, the Fermat root and the 3-adic budget.

theorem forced_ten {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P ∧
      (∀ q ∈ P \ {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, ∀ r ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), ¬ r ∣ q + 1) := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP hK_three E
  have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 (by norm_num)
  have g31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 (by norm_num)
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 389 g389 (by norm_num)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 (by norm_num)
  have hsub : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hsub, fun q hq r hr hrd => ?_⟩
  obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 389 g389 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 13 g13 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 131 g131 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 389 g389 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 2851 g2851 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 2851 g2851 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 131 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 101917 g101917 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · have := S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 101917 g101917 hrd (by norm_num)
    exact hqF (by subst this; simp)
  · exact S8 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hrd
  · exact S8 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hrd

theorem three_budget {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization 3 ≤ 19 := by
  have dn : (∏ p ∈ P, (p + 1)) ∣ 2 ^ (a + 1) * 3 ^ 19 * ∏ p ∈ P, p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hnp : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 : ∀ q ∈ P, q.factorization 3 = 0 := fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp h
      rw [heq] at h3
      exact h3 hq)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hkernel : (3 ^ 19 : ℕ).factorization 3 = 19 := Nat.factorization_pow_self Nat.prime_three
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ P, q.factorization 3 = 0 := Finset.sum_eq_zero hq0
  simpa [hz] using v

theorem budget_after {P : Finset ℕ} {R : ℕ} (hF : ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P) (hRP : R ∈ P)
    (hRF : R ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ)) (hbud : ∑ p ∈ P, (p + 1).factorization 3 ≤ 19) (hR3 : R % 3 = 2) :
    ∑ q ∈ P \ {R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}, (q + 1).factorization 3 ≤ 13 := by
  have hsub : ({R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ P := Finset.insert_subset_iff.mpr ⟨hRP, hF⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
  rw [Finset.sum_insert hRF] at hsplit
  have hF5 : ∑ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), (p + 1).factorization 3 = 5 := by decide +kernel
  have hR1 : 1 ≤ (R + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  omega

theorem fermat_witness {m : ℕ} (hm : 4 ∣ m) (hm0 : m ≠ 0) :
    ∃ t u z k : ℕ, 2 ≤ t ∧ Odd u ∧ m = 2 ^ t * u ∧
      z.Prime ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ m + 1 := by
  obtain ⟨t, u, hu, ht⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ht2 : 2 ≤ t := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hu
    rw [ht, hv] at hm
    interval_cases t <;> norm_num at hm <;> omega
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change (4 ^ (2 ^ s) + 1) % 3 = 2
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨z, hz, hzd, hz3⟩ := exists_prime_mod3 _ hmod
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hz hzd
  refine ⟨t, u, z, k, ht2, hu, ht, hz, hz3, hzd, hk, hzd.trans ?_⟩
  simpa [Nat.fermatNumber, ht, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1

theorem fermat_root {m s : ℕ} (hs : 2 ≤ s) (hm : 2 ^ s ∣ m) (hm0 : m ≠ 0) :
    ∃ R : ℕ, R.Prime ∧ R % 3 = 2 ∧ 2 ^ (s + 2) + 1 ≤ R ∧ R ∣ 2 ^ m + 1 := by
  have h4 : 4 ∣ m := (pow_dvd_pow 2 hs).trans hm
  obtain ⟨t, u, z, k, -, hu, hmu, hz, hz3, -, hk, hzd⟩ := fermat_witness h4 hm0
  have hst : s ≤ t := by
    by_contra hlt
    have hdiv : 2 ^ (t + 1) ∣ m := (pow_dvd_pow 2 (by omega)).trans hm
    rw [hmu, pow_succ] at hdiv
    have h2u : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv
    obtain ⟨v, hv⟩ := hu
    omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, zero_mul, zero_add] at hk
      exact absurd hk hz.ne_one
    · exact h0
  have hpow : 2 ^ (s + 2) ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := Nat.le_mul_of_pos_left _ hk0
  exact ⟨z, hz, hz3, by omega, hzd⟩

theorem double_zero {m d : ℕ} (hm : m % d = 0)
    (hn : m % (2*d) ≠ d) : m % (2*d) = 0 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
  have remainder : m % (2*d) = d * (t % 2) := by
    rw [ht, Nat.mul_comm 2 d, Nat.mul_mod_mul_left]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simpa [h] using remainder
  · exact (hn (by simpa [h] using remainder)).elim

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hiff he hd => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := fun hm3 => (Finset.mem_filter.mp hm3).2 (Finset.mem_singleton_self 3)
  have hPe : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    tauto
  obtain ⟨-, S2, -, -, -, -, -, -⟩ := facts hP hK_three balance
  obtain ⟨hFsub, hsat⟩ := forced_ten hP balance
  have hbud := three_budget hP h3P balance
  have hdvdP : ∀ {r : ℕ}, r ∈ P → r ∣ n := fun hr =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have hFdvd : ∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n := fun p hp => hdvdP (hFsub hp)
  rw [← hPe] at hsat
  have blocked := excluded_levels hP balance
  have high := excluded_high_levels hP balance
  set m := padicValNat 2 n with hmdef
  have pkg : ∀ s : ℕ, 20 ≤ s → 2 ^ s ∣ m → m ≠ 0 →
      ∃ R ∈ (n.primeFactors.erase 2).erase 3, R % 3 = 2 ∧ 2 ^ (s + 2) + 1 ≤ R ∧
        R ∣ 2 ^ m + 1 ∧
        ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {R, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
          (q + 1).factorization 3 ≤ 13 := by
    intro s hs hsm hm0
    obtain ⟨R, hR, hR3, hRge, hRd⟩ := fermat_root (by omega) hsm hm0
    have h22 : 4194304 ≤ 2 ^ (s + 2) := by
      calc (4194304 : ℕ) = 2 ^ 22 := by norm_num
        _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hRbig : 101917 < R := by omega
    have hRP : R ∈ P := S2 R hR (by omega)
      (fun hm3 => by have := Finset.mem_singleton.mp hm3; omega) hRd
    have hRF : R ∉ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    refine ⟨R, by rw [hPe]; exact hRP, hR3, hRge, hRd, ?_⟩
    rw [hPe]
    exact budget_after hFsub hRP hRF hbud hR3
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · omega
  have c20 : m % 1048576 = 0 := hd
  by_cases l20 : m % 2097152 = 1048576
  · have bound := h1 n h hiff he (by change m % 2097152 = 1048576; exact l20) hFdvd hsat
      (pkg 20 le_rfl (Nat.dvd_of_mod_eq_zero c20) hmpos.ne')
    exact bound.trans (le_max_left _ _)
  have c21 : m % 2097152 = 0 := double_zero c20 l20
  have c22 : m % 4194304 = 0 := by
    apply double_zero c21
    simpa using blocked 21 (by decide)
  have c23 : m % 8388608 = 0 := by
    apply double_zero c22
    simpa using blocked 22 (by decide)
  have c24 : m % 16777216 = 0 := by
    apply double_zero c23
    simpa using blocked 23 (by decide)
  by_cases l24 : m % 33554432 = 16777216
  · have bound := h2 n h hiff he (by change m % 33554432 = 16777216; exact l24) hFdvd hsat
      (pkg 24 (by norm_num) (Nat.dvd_of_mod_eq_zero c24) hmpos.ne')
    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
  have c25 : m % 33554432 = 0 := double_zero c24 l24
  have c26 : m % 67108864 = 0 := by
    apply double_zero c25
    simpa using blocked 25 (by decide)
  have c27 : m % 134217728 = 0 := by
    apply double_zero c26
    simpa using blocked 26 (by decide)
  have c28 : m % 268435456 = 0 := by
    apply double_zero c27
    simpa using blocked 27 (by decide)
  have c29 : m % 536870912 = 0 := by
    apply double_zero c28
    simpa using blocked 28 (by decide)
  have c30 : m % 1073741824 = 0 := by
    apply double_zero c29
    simpa using blocked 29 (by decide)
  have c31 : m % 2147483648 = 0 := by
    apply double_zero c30
    simpa using blocked 30 (by decide)
  have c32 : m % 4294967296 = 0 := by
    apply double_zero c31
    simpa using blocked 31 (by decide)
  have c33 : m % 8589934592 = 0 := by
    apply double_zero c32
    simpa using blocked 32 (by decide)
  have bound := h3 n h hiff he (Nat.dvd_of_mod_eq_zero c33) hmpos high hFdvd hsat
    (pkg 33 (by norm_num) (Nat.dvd_of_mod_eq_zero c33) hmpos.ne')
  exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2
