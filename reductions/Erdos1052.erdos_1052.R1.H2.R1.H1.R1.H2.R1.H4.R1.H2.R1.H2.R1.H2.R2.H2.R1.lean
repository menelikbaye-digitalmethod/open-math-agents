import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2
-- Credit: @nickolasnielsen23
-- Write v2(n) = 2m with m odd. Every prime of 2^(2m)+1 other than 5 is 1 mod 3 (no_bad_prime).
-- With the Aurifeuillian factorization of 4^d+1 this forces every divisor d of m to be 1 or 3 mod 8
-- (the observation of note #288390 by @cheflare, formalized here), and it removes 52 explicit primes
-- q with a certified prime r = 2 mod 3 dividing 4^q+1. The two hypotheses are the branches
-- m = 1 mod 8 and m = 3 mod 8 with these facts added. This prunes the branch; it does not bound it.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-- The branch m % 8 = 1 (v2(n) % 16 = 2). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (padicValNat 2 n / 2).Prime → 151^2 ≤ padicValNat 2 n / 2 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → 151 ≤ p) →
    padicValNat 2 n / 2 % 8 = 1 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ q ∈ ([163, 193, 251, 307, 313, 331, 337, 347, 401, 409, 419, 433, 449, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 809, 827, 881, 883, 929, 937, 947, 971, 1033, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1249, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1489] : List ℕ), ¬ q ∣ padicValNat 2 n / 2) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

/-- The branch m % 8 = 3 (v2(n) % 16 = 6). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    ¬ (padicValNat 2 n / 2).Prime → 151^2 ≤ padicValNat 2 n / 2 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → 151 ≤ p) →
    padicValNat 2 n / 2 % 8 = 3 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ q ∈ ([163, 193, 251, 307, 313, 331, 337, 347, 401, 409, 419, 433, 449, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 809, 827, 881, 883, 929, 937, 947, 971, 1033, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1249, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1489] : List ℕ), ¬ q ∣ padicValNat 2 n / 2) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2 (seed_of_odd_index)

theorem eleven_not_dvd {a : ℕ} (ha : a % 2 = 0) : ¬ 11 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  intro h
  have h1 : (2 ^ (2 * k) + 1) % 11 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [pow_mul] at h1
  have h5 : (2 ^ 2) ^ k % 11 = 4 ^ (k % 5) % 11 := by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  have hlt : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, h5] at h1
  interval_cases (k % 5) <;> norm_num at h1

theorem two_pow_mod15 (k : ℕ) : 2 ^ k % 15 = 2 ^ (k % 4) % 15 := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

/-- Aurifeuillian (Sophie Germain) factorization of 4^(2k+1)+1, with x = 2^k. -/
theorem aurifeuille (k : ℕ) : ∃ L M : ℕ, L * M = 2 ^ (2 * (2 * k + 1)) + 1 ∧
    L + 2 * 2 ^ k = 2 * 2 ^ k * 2 ^ k + 1 ∧ M = 2 * 2 ^ k * 2 ^ k + 2 * 2 ^ k + 1 := by
  have hpow : 2 ^ (2 * (2 * k + 1)) = 4 * (2 ^ k) ^ 4 := by ring
  rw [hpow]
  generalize 2 ^ k = x
  have hx : x ≤ x * x := Nat.le_mul_self x
  refine ⟨2 * x * x + 1 - 2 * x, 2 * x * x + 2 * x + 1, ?_, ?_, rfl⟩
  · have hle : 2 * x ≤ 2 * x * x + 1 := by nlinarith
    zify [hle]
    ring
  · have hle : 2 * x ≤ 2 * x * x + 1 := by nlinarith
    omega

/-- If d is 5 or 7 mod 8 then 4^d+1 has a prime factor q = 2 mod 3 other than 5. -/
theorem bad_prime_of_mod8 {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ≠ 5 ∧ q ∣ 2 ^ (2 * d) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  obtain ⟨L, M, hLM, hL, hM⟩ := aurifeuille k
  have hx := two_pow_mod15 k
  rw [← hLM]
  generalize 2 ^ k = x at hL hM hx
  rcases hd with h | h
  · have hk : k % 4 = 2 := by omega
    rw [hk] at hx
    obtain ⟨t, rfl⟩ : ∃ t, x = 15 * t + 4 := ⟨x / 15, by omega⟩
    have hM15 : M % 15 = 11 := by
      rw [hM]
      ring_nf
      omega
    obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 M (by omega)
    refine ⟨q, hq, hq3, ?_, hqd.trans (dvd_mul_left M L)⟩
    rintro rfl
    omega
  · have hk : k % 4 = 3 := by omega
    rw [hk] at hx
    obtain ⟨t, rfl⟩ : ∃ t, x = 15 * t + 8 := ⟨x / 15, by omega⟩
    have hL15 : L % 15 = 8 := by
      ring_nf at hL
      omega
    obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 L (by omega)
    refine ⟨q, hq, hq3, ?_, hqd.trans (dvd_mul_right L M)⟩
    rintro rfl
    omega

/-- Every prime factor of 2^a+1 other than 5 is 1 mod 3 on this branch. -/
theorem no_bad_prime {a e : ℕ} {P : Finset ℕ} (ha : a % 4 = 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hq5 : q ≠ 5) : ¬ q ∣ 2 ^ a + 1 := by
  intro hdiv
  have hK := prime_dvd_prime_pow (e := e) (z := 11) (by norm_num)
  obtain ⟨-, seed, uniq, -⟩ := facts hP hK E
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hq11 : q ∉ ({11} : Finset ℕ) := by
    intro h
    rw [Finset.mem_singleton] at h
    subst h
    exact eleven_not_dvd (by omega) hdiv
  have h5P := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have hqP := seed q hq hq2 hq11 hdiv
  have h := uniq 3 (by norm_num) (by decide) (by decide) 5 h5P q hqP (by decide) (by omega)
  exact hq5 h.symm

set_option maxHeartbeats 1000000 in
/-- Explicit primes excluded from m by a certified prime r = 2 mod 3 dividing 4^q+1. -/
theorem sieve {m : ℕ}
    (key : ∀ d q : ℕ, d ∣ m → q.Prime → q % 3 = 2 → q ≠ 5 → ¬ q ∣ 2 ^ (2 * d) + 1) :
    ∀ q ∈ ([163, 193, 251, 307, 313, 331, 337, 347, 401, 409, 419, 433, 449, 491, 499, 521, 523, 563, 569, 577, 617, 619, 659, 673, 691, 739, 761, 809, 827, 881, 883, 929, 937, 947, 971, 1033, 1051, 1097, 1123, 1129, 1163, 1187, 1201, 1249, 1289, 1297, 1307, 1361, 1409, 1427, 1451, 1489] : List ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ 653 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 773 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 5021 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 1229 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 42569 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 589181 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 5393 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2777 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 3209 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 1637 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 53633 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 1733 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 3593 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 3929 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 1997 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 16673 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 8369 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 51797 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 257189 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2309 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 86381 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2477 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 5273 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2693 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 11057 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2957 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 1567661 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 6473 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 36389 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 292493 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 3533 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 7433 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 802073 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 189401 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 19421 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 4133 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 92489 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 114089 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 4493 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 4517 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 37217 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 9497 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 2786321 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 529577 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 10313 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 5189 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 684869 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 157877 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 11273 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 713501 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 133493 hd (by norm_num) (by decide) (by decide) (by decide +kernel)
  · exact key _ 59561 hd (by norm_num) (by decide) (by decide) (by decide +kernel)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hs hnp hlarge hlow
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, h11n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11f (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have key : ∀ d q : ℕ, d ∣ padicValNat 2 n / 2 → q.Prime → q % 3 = 2 → q ≠ 5 →
      ¬ q ∣ 2 ^ (2 * d) + 1 :=
    fun d q hd hq h3 h5 hdiv => no_bad_prime hm hP E hq h3 h5 (seed_of_odd_index hm hd hdiv)
  have hdiv8 : ∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
    intro d hd
    have hodd : d % 2 = 1 := by
      obtain ⟨t, ht⟩ := hd
      have hm2 : (padicValNat 2 n / 2) % 2 = 1 := by omega
      rw [ht, Nat.mul_mod] at hm2
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · rw [h] at hm2
        simp at hm2
      · exact h
    by_contra hc
    obtain ⟨q, hq, hq3, hq5, hqd⟩ := bad_prime_of_mod8 (d := d) (by omega)
    exact key d q hd hq hq3 hq5 hqd
  have hsieve := sieve key
  rcases hdiv8 _ (dvd_refl _) with h | h
  · exact (hA n hn hu h6 he hm h20 h28 h7 h13 hs hnp hlarge hlow h hdiv8 hsieve).trans
      (le_max_left _ _)
  · exact (hB n hn hu h6 he hm h20 h28 h7 h13 hs hnp hlarge hlow h hdiv8 hsieve).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R1
