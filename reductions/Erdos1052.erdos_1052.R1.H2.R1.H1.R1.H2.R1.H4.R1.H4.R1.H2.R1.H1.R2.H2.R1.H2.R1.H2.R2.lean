import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
# Reduction of step H2 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1` (odd prime factors of a for z = 17)

Here a = padicValNat 2 n = 2 (mod 4), 17 is the only repeated odd prime, 3 does not divide a, and
the leaf already gives the simple-prime budget: every simple prime q is 1 mod 3 (q /= 3, 5), is not
4 mod 5, and is not 6 mod 7 unless q = 13.  Since the order of 2 mod 17 is 8 and a = 2 (mod 4),
17 does not divide 2^a + 1.  For every odd divisor d of a, 2^(2d) + 1 divides 2^a + 1, so every odd
prime c dividing 2^(2d) + 1 is a simple prime of n, and so is every odd prime (other than 17)
dividing c + 1 for a simple prime c (unitary perfect closure).
* If q = 5 or 7 (mod 8) is a prime factor of a (this covers 29 and 53), then 2q = 10 or 14 (mod 16),
  and the Aurifeuillean factor of 2^(2q) + 1 = (2v^2+2v+1)(2v^2+6v+5) (v = 2^((q-1)/2) - 1) that
  is 2 mod 3 is prime to 5 (computed mod 15) and to 17, so it has a simple prime 2 mod 3 other
  than 5.
* If q < 211, q /= 131, q = 1 or 3 (mod 8), q /= 3, an explicit chain of at most three primes
  reaches an excluded prime (for example q = 83: 997 | 2^166 + 1, 499 | 998, 499 = 4 mod 5;
  q = 11: 2113 | 2^22 + 1, 2113 = 6 mod 7).

Hence every odd prime factor q of a is 131 or satisfies q >= 211 and q = 1 or 3 (mod 8).
H1: 131 divides a.  H2: 131 does not divide a, so all odd prime factors of a are >= 211.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

/-- Open part 1: 131 divides a; every other odd prime factor q of a has q ≥ 211, q = 1, 3 (mod 8). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → 256 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 12 ≠ 6 → 58 ≤ padicValNat 2 n →
    131 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      q = 131 ∨ (211 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))) →
    padicValNat 2 n ≤ A

/-- Open part 2: every odd prime factor q of a has q ≥ 211 and q = 1, 3 (mod 8). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → 256 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 12 ≠ 6 → 58 ≤ padicValNat 2 n →
    ¬ 131 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      211 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    padicValNat 2 n ≤ A

theorem not_17_dvd {a : ℕ} (h : a % 4 = 2) : ¬ 17 ∣ 2 ^ a + 1 := by
  intro hd
  have h2 : 2 ^ a % 17 = 2 ^ (a % 8) % 17 := by
    conv_lhs => rw [← Nat.div_add_mod a 8, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h48 : a % 8 = 2 ∨ a % 8 = 6 := by omega
  have hd' : (2 ^ a + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, h2] at hd'
  rcases h48 with h8 | h8 <;> rw [h8] at hd' <;> norm_num at hd'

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
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hbud : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6))
    (ha : padicValNat 2 n % 4 = 2) (hD : D ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ P : Finset ℕ, ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ D → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ D) := by
  classical
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzpf : 17 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨up, seed, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 17)) E
  have hmem : ∀ c ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)),
      c.Prime ∧ c ≠ 2 ∧ c ≠ 17 ∧ c ∣ n := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton,
      Nat.mem_primeFactors] at hc
    exact ⟨hc.1.2.1, hc.1.1, hc.2, hc.1.2.2.1⟩
  refine ⟨_, fun c hc hc2 hc17 hcD => seed c hc hc2 (by simpa using hc17) (hcD.trans hD),
    fun c hc hc2 hc17 p hp hcp => up c hc hc2 (by simpa using hc17) p hp hcp, ?_, ?_, ?_, ?_⟩
  · intro c hc hc3
    obtain ⟨hcp, hc2, hc17, hcn⟩ := hmem c hc
    by_contra h5
    have h3 : c ≠ 3 := by rintro rfl; norm_num at hc3
    have := (hbud c hcp hc2 hc17 hcn).1 h3 h5
    omega
  · intro c hc
    obtain ⟨hcp, hc2, hc17, hcn⟩ := hmem c hc
    exact (hbud c hcp hc2 hc17 hcn).2.1
  · intro c hc hc7
    obtain ⟨hcp, hc2, hc17, hcn⟩ := hmem c hc
    by_contra h13
    exact (hbud c hcp hc2 hc17 hcn).2.2 h13 hc7
  · intro h17
    exact not_17_dvd ha (h17.trans hD)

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
theorem aurif_kill {P : Finset ℕ} {b : ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ b + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ b + 1)))
    (hb : b % 16 = 10 ∨ b % 16 = 14) : False := by
  obtain ⟨seed, -, h3, -, -, h17⟩ := hC
  have key : ∀ F : ℕ, F ∣ 2 ^ b + 1 → F % 3 = 2 → ¬ 5 ∣ F → False := by
    intro F hF hF3 hF5
    obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ b + 1 := hcF.trans hF
      have h2' : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      omega
    have hc17 : c ≠ 17 := by
      rintro rfl
      exact h17 (hcF.trans hF)
    have hc5 := h3 c (seed c hc hc2 hc17 (hcF.trans hF)) hc3
    rw [hc5] at hcF
    exact hF5 hcF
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


theorem kill_11 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 11) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 11) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (2113 : ℕ) ∈ P := seed 2113 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h7 2113 e0 (by norm_num)) (by norm_num)

theorem kill_17 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 17) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 17) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (137 : ℕ) ∈ P := seed 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 137 e0 (by norm_num)) (by norm_num)

theorem kill_19 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 19) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 19) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (229 : ℕ) ∈ P := seed 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 229 e0 (by norm_num)

theorem kill_41 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 41) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 41) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (10169 : ℕ) ∈ P := seed 10169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 10169 e0 (by norm_num)) (by norm_num)

theorem kill_43 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 43) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 43) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (173 : ℕ) ∈ P := seed 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 173 e0 (by norm_num)) (by norm_num)

theorem kill_59 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 59) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 59) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (1181 : ℕ) ∈ P := seed 1181 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 1181 e0 (by norm_num)) (by norm_num)

theorem kill_67 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 67) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 67) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (269 : ℕ) ∈ P := seed 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 269 e0 (by norm_num)) (by norm_num)

theorem kill_73 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 73) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 73) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (293 : ℕ) ∈ P := seed 293 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 293 e0 (by norm_num)) (by norm_num)

theorem kill_83 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 83) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 83) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (997 : ℕ) ∈ P := seed 997 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (499 : ℕ) ∈ P := up 499 (by norm_num) (by norm_num) (by norm_num) 997 e0 (by norm_num)
  exact h5 499 e1 (by norm_num)

theorem kill_89 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 89) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 89) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (1069 : ℕ) ∈ P := seed 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 1069 e0 (by norm_num)

theorem kill_97 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 97) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 97) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (389 : ℕ) ∈ P := seed 389 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 389 e0 (by norm_num)) (by norm_num)

theorem kill_107 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 107) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 107) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (857 : ℕ) ∈ P := seed 857 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 857 e0 (by norm_num)) (by norm_num)

theorem kill_113 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 113) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 113) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (58309 : ℕ) ∈ P := seed 58309 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 58309 e0 (by norm_num)

theorem kill_137 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 137) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 137) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (189061 : ℕ) ∈ P := seed 189061 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 189061) (a := 137) (b := 2) (by norm_num))
  have e1 : (94531 : ℕ) ∈ P := up 94531 (by norm_num) (by norm_num) (by norm_num) 189061 e0 (by norm_num)
  have e2 : (23633 : ℕ) ∈ P := up 23633 (by norm_num) (by norm_num) (by norm_num) 94531 e1 (by norm_num)
  exact absurd (h3 23633 e2 (by norm_num)) (by norm_num)

theorem kill_139 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 139) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 139) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (557 : ℕ) ∈ P := seed 557 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 557) (a := 139) (b := 2) (by norm_num))
  exact absurd (h3 557 e0 (by norm_num)) (by norm_num)

theorem kill_163 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 163) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 163) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (653 : ℕ) ∈ P := seed 653 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 653) (a := 163) (b := 2) (by norm_num))
  exact absurd (h3 653 e0 (by norm_num)) (by norm_num)

theorem kill_179 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 179) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 179) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (31815461 : ℕ) ∈ P := seed 31815461 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 31815461) (a := 179) (b := 2) (by norm_num))
  exact absurd (h3 31815461 e0 (by norm_num)) (by norm_num)

theorem kill_193 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * 193) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * 193) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, h7, -⟩ := hC
  have e0 : (773 : ℕ) ∈ P := seed 773 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 773) (a := 193) (b := 2) (by norm_num))
  exact absurd (h3 773 e0 (by norm_num)) (by norm_num)

/-- Every odd prime q other than 3 and 131 with q < 211, and every odd prime q = 5, 7 (mod 8),
is excluded. -/
theorem kill_all {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (hq1 : q % 2 = 1) (hq3 : q ≠ 3)
    (hbad : ¬ (q = 131 ∨ (211 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))))
    (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ (2 ^ (2 * q) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧
      (∀ c ∈ P, c % 7 = 6 → c = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1))) : False := by
  by_cases h8 : q % 8 = 5 ∨ q % 8 = 7
  · exact aurif_kill hC (by omega)
  · have hlt : q < 211 := by omega
    have hmem : q ∈ ({11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 137, 139, 163, 179, 193} : Finset ℕ) := by
      interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_11 hC
    · exact kill_17 hC
    · exact kill_19 hC
    · exact kill_41 hC
    · exact kill_43 hC
    · exact kill_59 hC
    · exact kill_67 hC
    · exact kill_73 hC
    · exact kill_83 hC
    · exact kill_89 hC
    · exact kill_97 hC
    · exact kill_107 hC
    · exact kill_113 hC
    · exact kill_137 hC
    · exact kill_139 hC
    · exact kill_163 hC
    · exact kill_179 hC
    · exact kill_193 hC

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he0 he256 h3n h5n h7n h13n hbud hq13 ha4 ha12 ha58 _
  have hno3 : ¬ 3 ∣ padicValNat 2 n := by
    rintro ⟨k, hk⟩
    omega
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      q = 131 ∨ (211 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) := by
    intro q hq hq2 hqa
    by_contra hbad
    have hq1 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hq3 : q ≠ 3 := by rintro rfl; exact hno3 hqa
    obtain ⟨P, hC⟩ := closed_of hn hu hbud ha4 (dvd_of_odd_factor ha4 hq1 hqa)
    exact kill_all hq hq1 hq3 hbad hC
  by_cases h131 : 131 ∣ padicValNat 2 n
  · exact le_trans (hA n hn hu he0 he256 h3n h5n h7n h13n hbud hq13 ha4 ha12 ha58 h131 hall)
      (le_max_left _ _)
  · refine le_trans (hB n hn hu he0 he256 h3n h5n h7n h13n hbud hq13 ha4 ha12 ha58 h131 ?_)
      (le_max_right _ _)
    intro q hq hq2 hqa
    rcases hall q hq hq2 hqa with rfl | h
    · exact absurd hqa h131
    · exact h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2
