import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1

/-!
# Reduction of step H2 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1` (odd prime factors of a for z = 5)

Here a = padicValNat 2 n = 2 (mod 4), 5 is the only repeated odd prime, and the leaf's `clean`
hypothesis says no simple prime q (q /= 2, 5) has 3 | q + 1, i.e. no simple prime is 2 mod 3.
For every odd divisor d of a, 2^(2d) + 1 divides 2^a + 1, so every odd prime c /= 5 dividing
2^(2d) + 1 is a simple prime of n, and so is every odd prime (other than 5) dividing c + 1 for a
simple prime c (unitary perfect closure).
* If q = 5 or 7 (mod 8) is a prime factor of a, then 2q = 10 or 14 (mod 16), and the
  Aurifeuillean factor of 2^(2q) + 1 = (2v^2+2v+1)(2v^2+6v+5) (v = 2^((q-1)/2) - 1) that is
  2 mod 3 is prime to 5 (computed mod 15), so it has a prime factor 2 mod 3 other than 5, which is a
  simple prime 2 mod 3.
* If 137 <= q < 283, q /= 211, q = 1 or 3 (mod 8), an explicit chain of at most three primes
  reaches a simple prime 2 mod 3 (for example q = 139: 557 | 2^278 + 1, 557 = 2 mod 3;
  q = 227: 5449 | 2^454 + 1, 109 | 5450, 11 | 110).
Together with the leaf's sieve d < 137, every odd prime factor q of a is 211 or satisfies q >= 283
and q = 1 or 3 (mod 8).  H1: 211 divides a.  H2: 211 does not divide a.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1.H2
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

/-- Open part 1: 211 divides a; every other odd prime factor q of a has q ≥ 283, q = 1, 3 (mod 8). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    211 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      q = 211 ∨ (283 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 103 ∉ n.primeFactors →
    padicValNat 2 n ≤ A

/-- Open part 2: every odd prime factor q of a has q ≥ 283 and q = 1, 3 (mod 8). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    103 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    n.factorization 5 % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ n.factorization 5 → d % 6 = 1 ∧ 103 ≤ d) →
    274 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    ¬ 211 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      283 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    (∀ r ∈ ({7, 13, 19, 31} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 103 ∉ n.primeFactors →
    padicValNat 2 n ≤ A

theorem dvd_of_odd_factor {a q : ℕ} (ha : a % 4 = 2) (hq : q % 2 = 1) (hqa : q ∣ a) :
    2 ^ (2 * q) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨t, rfl⟩ := hqa
  have ht : t % 2 = 0 := by
    have h1 : (q * t) % 2 = 0 := by omega
    rw [Nat.mul_mod, hq] at h1
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
  have hs : s % 2 = 1 := by
    have e : q * (2 * s) = 2 * (q * s) := by ring
    rw [e] at ha
    have h1 : (q * s) % 2 = 1 := by omega
    rw [Nat.mul_mod, hq] at h1
    omega
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * q)) 1 (n := s) (Nat.odd_iff.mpr hs)
  rw [one_pow, ← pow_mul] at h
  have e : 2 * q * s = q * (2 * s) := by ring
  rw [e] at h
  exact h

theorem closed_of {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hclean : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1)
    (hD : D ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ P : Finset ℕ, ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ D → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2)) := by
  classical
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzpf : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨up, seed, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 5)) E
  refine ⟨_, fun c hc hc2 hc5 hcD => seed c hc hc2 (by simpa using hc5) (hcD.trans hD),
    fun c hc hc2 hc5 p hp hcp => up c hc hc2 (by simpa using hc5) p hp hcp, ?_⟩
  intro c hc hc3
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton] at hc
  exact hclean c hc.1.2 hc.1.1 hc.2 (by omega)

/-- Divisibility of 2^(a+b+d) + 1 checked through the residues of 2^a, 2^b, 2^d. -/
theorem dvd_split3 {c a b d : ℕ} (h : ((2 ^ a % c) * (2 ^ b % c) * (2 ^ d % c) + 1) % c = 0) :
    c ∣ 2 ^ (a + b + d) + 1 := by
  have hm : 2 ^ a * 2 ^ b * 2 ^ d + 1 ≡ (2 ^ a % c) * (2 ^ b % c) * (2 ^ d % c) + 1 [MOD c] :=
    ((((Nat.mod_modEq _ _).symm.mul (Nat.mod_modEq _ _).symm).mul (Nat.mod_modEq _ _).symm)).add_right 1
  rw [pow_add, pow_add]
  exact Nat.dvd_of_mod_eq_zero (Eq.trans hm h)

/-- Divisibility of 2^(ab) + 1 checked through the residue of 2^a. -/
theorem dvd_split {c a b : ℕ} (h : ((2 ^ a % c) ^ b + 1) % c = 0) : c ∣ 2 ^ (a * b) + 1 := by
  have hm : (2 ^ a) ^ b + 1 ≡ (2 ^ a % c) ^ b + 1 [MOD c] :=
    (((Nat.mod_modEq _ _).symm).pow b).add_right 1
  rw [pow_mul]
  exact Nat.dvd_of_mod_eq_zero (Eq.trans hm h)

theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring

theorem two_pow_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by
  ring

theorem two_pow_mod_fifteen_two (k : ℕ) (hk : k % 4 = 2) : 2 ^ k % 15 = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mod_fifteen_three (k : ℕ) (hk : k % 4 = 3) : 2 ^ k % 15 = 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem plus_mod_fifteen (v : ℕ) (hv : v % 15 = 3) : (2 * v * v + 6 * v + 5) % 15 = 11 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]

theorem minus_mod_fifteen (v : ℕ) (hv : v % 15 = 7) : (2 * v * v + 2 * v + 1) % 15 = 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 7 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 7) * (15 * t + 7) + 2 * (15 * t + 7) + 1
      = 8 + 15 * (30 * t * t + 30 * t + 7) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-- The case 2q = 10 or 14 (mod 16): the Aurifeuillean factor 2 mod 3 of 2^(2q) + 1. -/
theorem aurif_kill {P : Finset ℕ} {b : ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ b + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2)))
    (hb : b % 16 = 10 ∨ b % 16 = 14) : False := by
  obtain ⟨seed, -, h3⟩ := hC
  have key : ∀ F : ℕ, F ∣ 2 ^ b + 1 → F % 3 = 2 → ¬ 5 ∣ F → False := by
    intro F hF hF3 hF5
    obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ b + 1 := hcF.trans hF
      have h2' : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      omega
    have hc5 : c ≠ 5 := by
      rintro rfl
      exact hF5 hcF
    exact h3 c (seed c hc hc2 hc5 (hcF.trans hF)) hc3
  obtain ⟨k, hk⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ k = v + 1 := ⟨2 ^ k - 1, by omega⟩
  have hfac : 2 ^ b + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
    rw [hk, two_pow_four_mul_add_two, hv, aurif_identity]
  rcases hb with h16 | h16
  · have h15 := two_pow_mod_fifteen_two k (by omega)
    have hM := plus_mod_fifteen v (by omega)
    exact key (2 * v * v + 6 * v + 5) (by rw [hfac]; exact dvd_mul_left _ _) (by omega) (by omega)
  · have h15 := two_pow_mod_fifteen_three k (by omega)
    have hL := minus_mod_fifteen v (by omega)
    exact key (2 * v * v + 2 * v + 1) (by rw [hfac]; exact dvd_mul_right _ _) (by omega) (by omega)


theorem kill_137 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 137) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (189061 : ℕ) ∈ P := seed 189061 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 189061) (a := 92) (b := 91) (d := 91) (by norm_num))
  have e1 : (94531 : ℕ) ∈ P := up 94531 (by norm_num) (by norm_num) (by norm_num) 189061 e0 (by norm_num)
  have e2 : (23633 : ℕ) ∈ P := up 23633 (by norm_num) (by norm_num) (by norm_num) 94531 e1 (by norm_num)
  exact h3 23633 e2 (by norm_num)

theorem kill_139 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 139) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (557 : ℕ) ∈ P := seed 557 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 557) (a := 94) (b := 92) (d := 92) (by norm_num))
  exact h3 557 e0 (by norm_num)

theorem kill_163 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 163) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (653 : ℕ) ∈ P := seed 653 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 653) (a := 110) (b := 108) (d := 108) (by norm_num))
  exact h3 653 e0 (by norm_num)

theorem kill_179 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 179) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (31815461 : ℕ) ∈ P := seed 31815461 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 31815461) (a := 120) (b := 119) (d := 119) (by norm_num))
  exact h3 31815461 e0 (by norm_num)

theorem kill_193 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 193) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (773 : ℕ) ∈ P := seed 773 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 773) (a := 130) (b := 128) (d := 128) (by norm_num))
  exact h3 773 e0 (by norm_num)

theorem kill_227 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 227) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (5449 : ℕ) ∈ P := seed 5449 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 5449) (a := 152) (b := 151) (d := 151) (by norm_num))
  have e1 : (109 : ℕ) ∈ P := up 109 (by norm_num) (by norm_num) (by norm_num) 5449 e0 (by norm_num)
  have e2 : (11 : ℕ) ∈ P := up 11 (by norm_num) (by norm_num) (by norm_num) 109 e1 (by norm_num)
  exact h3 11 e2 (by norm_num)

theorem kill_233 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 233) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (3108221 : ℕ) ∈ P := seed 3108221 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 3108221) (a := 156) (b := 155) (d := 155) (by norm_num))
  exact h3 3108221 e0 (by norm_num)

theorem kill_241 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 241) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (15594629 : ℕ) ∈ P := seed 15594629 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 15594629) (a := 162) (b := 160) (d := 160) (by norm_num))
  exact h3 15594629 e0 (by norm_num)

theorem kill_251 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 251) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (5021 : ℕ) ∈ P := seed 5021 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 5021) (a := 168) (b := 167) (d := 167) (by norm_num))
  exact h3 5021 e0 (by norm_num)

theorem kill_257 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 257) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (28564009 : ℕ) ∈ P := seed 28564009 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 28564009) (a := 172) (b := 171) (d := 171) (by norm_num))
  have e1 : (71 : ℕ) ∈ P := up 71 (by norm_num) (by norm_num) (by norm_num) 28564009 e0 (by norm_num)
  exact h3 71 e1 (by norm_num)

theorem kill_281 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * 281) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  obtain ⟨seed, up, h3⟩ := hC
  have e0 : (3827221 : ℕ) ∈ P := seed 3827221 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split3 (c := 3827221) (a := 188) (b := 187) (d := 187) (by norm_num))
  have e1 : (461 : ℕ) ∈ P := up 461 (by norm_num) (by norm_num) (by norm_num) 3827221 e0 (by norm_num)
  exact h3 461 e1 (by norm_num)

/-- Every odd prime q with 137 ≤ q < 283, q ≠ 211, and every odd prime q = 5, 7 (mod 8),
is excluded. -/
theorem kill_all {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (hq1 : q % 2 = 1) (h137 : 137 ≤ q)
    (hbad : ¬ (q = 211 ∨ (283 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))))
    (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ (2 ^ (2 * q) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 ≠ 2))) : False := by
  by_cases h8 : q % 8 = 5 ∨ q % 8 = 7
  · exact aurif_kill hC (by omega)
  · have hlt : q < 283 := by omega
    have hmem : q ∈ ({137, 139, 163, 179, 193, 227, 233, 241, 251, 257, 281} : Finset ℕ) := by
      interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_137 hC
    · exact kill_139 hC
    · exact kill_163 hC
    · exact kill_179 hC
    · exact kill_193 hC
    · exact kill_227 hC
    · exact kill_233 hC
    · exact kill_241 hC
    · exact kill_251 hC
    · exact kill_257 hC
    · exact kill_281 hC

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu x1 x2 x3 x4 x5 ha4 hsv y0 hclean y2 t0 t1 t2
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      q = 211 ∨ (283 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) := by
    intro q hq hq2 hqa
    by_contra hbad
    have hq1 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h137 : 137 ≤ q := by
      by_contra hlt
      exact hsv q hq (by have := hq.two_le; omega) (by omega) hqa
    obtain ⟨P, hC⟩ := closed_of hn hu hclean (dvd_of_odd_factor ha4 hq1 hqa)
    exact kill_all hq hq1 h137 hbad hC
  by_cases h211 : 211 ∣ padicValNat 2 n
  · exact le_trans (hA n hn hu x1 x2 x3 x4 x5 ha4 h211 hall y0 hclean y2 t0 t1 t2) (le_max_left _ _)
  · refine le_trans (hB n hn hu x1 x2 x3 x4 x5 ha4 h211 ?_ y0 hclean y2 t0 t1 t2) (le_max_right _ _)
    intro q hq hq2 hqa
    rcases hall q hq hq2 hqa with rfl | h
    · exact absurd hqa h211
    · exact h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1
