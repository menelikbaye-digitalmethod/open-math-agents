import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1

/-!
# Reduction of step H3 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R2.H1.R1` (a further dyadic level of the repeated-41 exponent e)

Here a = padicValNat 2 n = 2 (mod 4), 41 is the only repeated odd prime, and a is not 10 mod 20,
so 41 does not divide 2^a + 1 (the order of 2 mod 41 is 20).  For every odd divisor d of a,
2^(2d) + 1 divides 2^a + 1, so every odd prime c (other than 41) dividing 2^(2d) + 1 is a simple
prime of n, and so is every odd prime (other than 41) dividing c + 1 for a simple prime c
(unitary perfect closure).  By the parent lemmas `no_three_supplier` / `no_five_supplier`, the
only simple prime that is 2 mod 3 is 5, and no simple prime is 4 mod 5.
* If q = 5 or 7 (mod 8) is a prime factor of a, then 2q = 10 or 14 (mod 16), and the
  Aurifeuillean factor of 2^(2q) + 1 = (2v^2+2v+1)(2v^2+6v+5) (v = 2^((q-1)/2) - 1) that is
  2 mod 3 is prime to 5 (computed mod 15) and to 41, so it has a simple prime 2 mod 3 other than 5.
* If q < 131, q = 1 or 3 (mod 8), q /= 3, an explicit chain of at most two primes reaches an
  excluded prime (for example q = 11: 397 | 2^22 + 1, 199 | 398, 199 = 4 mod 5).
* 9 does not divide a: 109 | 2^18 + 1, 11 | 110, and 11 = 2 mod 3.

Hence 9 does not divide a and every odd prime factor q of a is 3 or satisfies q >= 131 and
q = 1 or 3 (mod 8).  H1 is the step with these two new premises.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R2.H1.R1.H3
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

/-- Open part 1: 3 does not divide a, and every odd prime factor q of a has q ≥ 131 and
q = 1, 3 (mod 8). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) →
    n.factorization 41 % 67108864 = 33554432 →
    (∀ d ∈ ({3, 5, 13, 17, 23, 29, 41, 43, 59, 67, 83, 97} : Finset ℕ),
      n.factorization 41 % (67108864 * d) ≠ 33554432 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    padicValNat 2 n ≤ A

/-- Open part 2: 3 divides a exactly once, and every prime factor q > 3 of a has q ≥ 211 and
q = 1, 3 (mod 8). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) →
    n.factorization 41 % 67108864 = 33554432 →
    (∀ d ∈ ({3, 5, 13, 17, 23, 29, 41, 43, 59, 67, 83, 97} : Finset ℕ),
      n.factorization 41 % (67108864 * d) ≠ 33554432 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ padicValNat 2 n →
      211 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    padicValNat 2 n ≤ A

theorem not_41_dvd {a : ℕ} (h : a % 20 ≠ 10) : ¬ 41 ∣ 2 ^ a + 1 := by
  intro hd
  have h2 : 2 ^ a % 41 = 2 ^ (a % 20) % 41 := by
    conv_lhs => rw [← Nat.div_add_mod a 20, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : a % 20 < 20 := Nat.mod_lt _ (by norm_num)
  have hd' : (2 ^ a + 1) % 41 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, h2] at hd'
  generalize a % 20 = r at h hr hd'
  interval_cases r <;> first | exact absurd rfl h | norm_num at hd'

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
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 41)
    (ha : padicValNat 2 n % 4 = 2) (h20 : padicValNat 2 n % 20 ≠ 10)
    (hD : D ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ P : Finset ℕ, ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ D → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ D) := by
  classical
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzpf : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨up, seed, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  refine ⟨_, fun c hc hc2 hc41 hcD => seed c hc hc2 (by simpa using hc41) (hcD.trans hD),
    fun c hc hc2 hc41 p hp hcp => up c hc hc2 (by simpa using hc41) p hp hcp, ?_, ?_, ?_⟩
  · intro c hc hc3
    by_contra h5
    exact OMA.FortyOneLevels.no_three_supplier hP E ha hc h5 (by omega)
  · intro c hc hc5
    exact OMA.FortyOneLevels.no_five_supplier hP E ha hc (by omega)
  · intro h41
    exact not_41_dvd h20 (h41.trans hD)

theorem closed_of3 {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 41)
    (ha : padicValNat 2 n % 4 = 2) (h20 : padicValNat 2 n % 20 ≠ 10)
    (h3a : 3 ∣ padicValNat 2 n) (hD : D ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ P : Finset ℕ, ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ D → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ D ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13)) := by
  classical
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzpf : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨up, seed, uniq, excl, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have h13 : 13 ∣ 2 ^ padicValNat 2 n + 1 :=
    dvd_trans (by norm_num : 13 ∣ 2 ^ (2 * 3) + 1) (dvd_of_odd_factor ha (by norm_num) h3a)
  have h13P := seed 13 (by norm_num) (by norm_num) (by simp) h13
  refine ⟨_, fun c hc hc2 hc41 hcD => seed c hc hc2 (by simpa using hc41) (hcD.trans hD),
    fun c hc hc2 hc41 p hp hcp => up c hc hc2 (by simpa using hc41) p hp hcp, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc3
    by_contra h5
    exact OMA.FortyOneLevels.no_three_supplier hP E ha hc h5 (by omega)
  · intro c hc hc5
    exact OMA.FortyOneLevels.no_five_supplier hP E ha hc (by omega)
  · intro h41
    exact not_41_dvd h20 (h41.trans hD)
  · intro c hc hc13
    exact excl 13 (by norm_num) (by norm_num) (by simp) h13 c hc (by omega)
  · intro c hc hc7
    exact uniq 7 (by norm_num) (by norm_num) (by simp) c hc 13 h13P (by omega) (by norm_num)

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
theorem aurif_kill {P : Finset ℕ} {b : ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ b + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ b + 1)))
    (hb : b % 16 = 10 ∨ b % 16 = 14) : False := by
  obtain ⟨seed, -, h3, -, h41⟩ := hC
  have key : ∀ F : ℕ, F ∣ 2 ^ b + 1 → F % 3 = 2 → ¬ 5 ∣ F → False := by
    intro F hF hF3 hF5
    obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ b + 1 := hcF.trans hF
      have h2' : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
      omega
    have hc41 : c ≠ 41 := by
      rintro rfl
      exact h41 (hcF.trans hF)
    have hc5 := h3 c (seed c hc hc2 hc41 (hcF.trans hF)) hc3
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


theorem kill_11 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 11) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 11) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (397 : ℕ) ∈ P := seed 397 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (199 : ℕ) ∈ P := up 199 (by norm_num) (by norm_num) (by norm_num) 397 e0 (by norm_num)
  exact h5 199 e1 (by norm_num)

theorem kill_17 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 17) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 17) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (137 : ℕ) ∈ P := seed 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 137 e0 (by norm_num)) (by norm_num)

theorem kill_19 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 19) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 19) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (229 : ℕ) ∈ P := seed 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 229 e0 (by norm_num)

theorem kill_41 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 41) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 41) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (10169 : ℕ) ∈ P := seed 10169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 10169 e0 (by norm_num)) (by norm_num)

theorem kill_43 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 43) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 43) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (173 : ℕ) ∈ P := seed 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 173 e0 (by norm_num)) (by norm_num)

theorem kill_59 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 59) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 59) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (1181 : ℕ) ∈ P := seed 1181 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 1181 e0 (by norm_num)) (by norm_num)

theorem kill_67 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 67) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 67) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (269 : ℕ) ∈ P := seed 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 269 e0 (by norm_num)) (by norm_num)

theorem kill_73 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 73) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 73) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (293 : ℕ) ∈ P := seed 293 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 293 e0 (by norm_num)) (by norm_num)

theorem kill_83 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 83) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 83) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (997 : ℕ) ∈ P := seed 997 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (499 : ℕ) ∈ P := up 499 (by norm_num) (by norm_num) (by norm_num) 997 e0 (by norm_num)
  exact h5 499 e1 (by norm_num)

theorem kill_89 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 89) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 89) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (1069 : ℕ) ∈ P := seed 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 1069 e0 (by norm_num)

theorem kill_97 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 97) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 97) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (389 : ℕ) ∈ P := seed 389 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 389 e0 (by norm_num)) (by norm_num)

theorem kill_107 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 107) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 107) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (857 : ℕ) ∈ P := seed 857 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact absurd (h3 857 e0 (by norm_num)) (by norm_num)

theorem kill_113 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 113) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 113) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (58309 : ℕ) ∈ P := seed 58309 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5 58309 e0 (by norm_num)

theorem kill_9 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * 9) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * 9) + 1))) : False := by
  obtain ⟨seed, up, h3, h5, -⟩ := hC
  have e0 : (109 : ℕ) ∈ P := seed 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (11 : ℕ) ∈ P := up 11 (by norm_num) (by norm_num) (by norm_num) 109 e0 (by norm_num)
  exact absurd (h3 11 e1 (by norm_num)) (by norm_num)

/-- Every odd prime q other than 3 with q < 131, and every odd prime q = 5, 7 (mod 8), is excluded. -/
theorem kill_all {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (hq1 : q % 2 = 1)
    (hbad : ¬ (q = 3 ∨ (131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3))))
    (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * q) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * q) + 1))) : False := by
  by_cases h8 : q % 8 = 5 ∨ q % 8 = 7
  · exact aurif_kill hC (by omega)
  · have hlt : q < 131 := by omega
    have hmem : q ∈ ({11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113} : Finset ℕ) := by
      interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem kill3_131 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 131)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 131)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (14149 : ℕ) ∈ P := seed 14149 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 14149) (a := 131) (b := 6) (by norm_num))
  exact h5 14149 e0 (by norm_num)

theorem kill3_137 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 137)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 137)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (103573 : ℕ) ∈ P := seed 103573 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 103573) (a := 137) (b := 6) (by norm_num))
  have e1 : (51787 : ℕ) ∈ P := up 51787 (by norm_num) (by norm_num) (by norm_num) 103573 e0 (by norm_num)
  have e2 : (11 : ℕ) ∈ P := up 11 (by norm_num) (by norm_num) (by norm_num) 51787 e1 (by norm_num)
  exact absurd (h3 11 e2 (by norm_num)) (by norm_num)

theorem kill3_139 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 139)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 139)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (557 : ℕ) ∈ P := seed 557 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 557) (a := 139) (b := 6) (by norm_num))
  exact absurd (h3 557 e0 (by norm_num)) (by norm_num)

theorem kill3_163 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 163)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 163)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (653 : ℕ) ∈ P := seed 653 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 653) (a := 163) (b := 6) (by norm_num))
  exact absurd (h3 653 e0 (by norm_num)) (by norm_num)

theorem kill3_179 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 179)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 179)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (111697 : ℕ) ∈ P := seed 111697 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 111697) (a := 179) (b := 6) (by norm_num))
  have e1 : (55849 : ℕ) ∈ P := up 55849 (by norm_num) (by norm_num) (by norm_num) 111697 e0 (by norm_num)
  exact h5 55849 e1 (by norm_num)

theorem kill3_193 {P : Finset ℕ} (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * 193)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * 193)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  obtain ⟨seed, up, h3, h5, -, -, -⟩ := hC
  have e0 : (773 : ℕ) ∈ P := seed 773 (by norm_num) (by norm_num) (by norm_num)
    (by simpa using dvd_split (c := 773) (a := 193) (b := 6) (by norm_num))
  exact absurd (h3 773 e0 (by norm_num)) (by norm_num)

/-- When 3 divides a, the primes 131 ≤ q < 211 with q = 1, 3 (mod 8) are excluded too. -/
theorem kill3_all {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (h131 : 131 ≤ q) (hlt : q < 211)
    (h8 : q % 8 = 1 ∨ q % 8 = 3) (hC : ((∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → c ∣ (2 ^ (2 * (3 * q)) + 1) → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 41 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c ∈ P, c % 3 = 2 → c = 5) ∧ (∀ c ∈ P, c % 5 ≠ 4) ∧ ¬ 41 ∣ (2 ^ (2 * (3 * q)) + 1) ∧
      (∀ c ∈ P, c % 13 ≠ 12) ∧ (∀ c ∈ P, c % 7 = 6 → c = 13))) : False := by
  have hmem : q ∈ ({131, 137, 139, 163, 179, 193} : Finset ℕ) := by
    interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill3_131 hC
  · exact kill3_137 hC
  · exact kill3_139 hC
  · exact kill3_163 hC
  · exact kill3_179 hC
  · exact kill3_193 hC

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he hk h20 h28 ha
  have hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      q = 3 ∨ (131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) := by
    intro q hq hq2 hqa
    by_contra hbad
    have hq1 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    obtain ⟨P, hC⟩ := closed_of hn hu ha h20 (dvd_of_odd_factor ha hq1 hqa)
    exact kill_all hq hq1 hbad hC
  by_cases h3 : 3 ∣ padicValNat 2 n
  · have h9 : ¬ 9 ∣ padicValNat 2 n := by
      intro h9
      obtain ⟨P, hC⟩ := closed_of hn hu ha h20 (dvd_of_odd_factor ha (by norm_num) h9)
      exact kill_9 hC
    refine le_trans (hB n hn hu he hk h20 h28 ha h3 h9 ?_) (le_max_right _ _)
    intro q hq hq2 hq3 hqa
    have hq' := hall q hq hq2 hqa
    have hq'' : 131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3) := hq'.resolve_left hq3
    refine ⟨?_, hq''.2⟩
    by_contra hlt
    have hcop : Nat.Coprime 3 q := (Nat.coprime_primes (by norm_num) hq).mpr (Ne.symm hq3)
    have h3q : 3 * q ∣ padicValNat 2 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 hqa
    have hq1 : (3 * q) % 2 = 1 := by
      have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2); omega
    obtain ⟨P, hC⟩ := closed_of3 hn hu ha h20 h3 (dvd_of_odd_factor ha hq1 h3q)
    exact kill3_all hq hq''.1 (by omega) hq''.2 hC
  · refine le_trans (hA n hn hu he hk h20 h28 ha h3 ?_) (le_max_left _ _)
    intro q hq hq2 hqa
    have hq3 : q ≠ 3 := by rintro rfl; exact h3 hqa
    exact (hall q hq hq2 hqa).resolve_left hq3


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1_H3_R1
