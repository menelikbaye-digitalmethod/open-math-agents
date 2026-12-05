import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1` (unique repeated prime 3, 3^764 ∥ n, a = padicValNat 2 n = 2 mod 4)

Write P for the simple odd primes of n.  The unitary balance
(2^a + 1)(1 + 3^764) ∏_P (p + 1) = 2^(a+1) 3^764 ∏_P p shows: every odd prime other than 3 of
2^a + 1, of 1 + 3^764, or of p + 1 (p ∈ P) lies in P, and each such prime divides exactly one of
these factors.  Hence, as 5 | 2^a + 1 and 41 | 1 + 3^764, no p ∈ P is 4 mod 5 or 40 mod 41, and no
p ∈ P is -1 modulo a prime of 2^a + 1.

For an odd prime q | a, 2^(2q) + 1 divides 2^a + 1, so its odd prime factors are in P.
* q ∈ {7, 13, 23, 31, 37, 47, 53, 61, 71}: excluded directly by the residue hypotheses
  (a mod 4q ≠ 2q, i.e. d = 2q in the list).
* q ∈ {101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397}:
  an explicit chain of primes c_0 | 2^(2q) + 1, c_(i+1) | c_i + 1 ends in a prime of P that is
  4 mod 5, 40 mod 41, or -1 mod a prime of 2^(2q) + 1: impossible.
H1 is the original bound with the newly proven constraint that every prime q | a with
q = 5, 7 (mod 8), q > 5 has q ≥ 79 and q outside the killed list.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)

/-- Open part 1: the bound for the primes 5 mod 8, given that every prime q | a, q > 5,
q = 5, 7 (mod 8) has q ≥ 79 and avoids the primes killed here. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7)),
      79 ≤ q ∧ q ∉ ({101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397} : Finset ℕ)) →
    ∀ p ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ p % 8 = 5), p ≤ P

/-- Open part 2: the bound for the primes 7 mod 8, under the same new constraint. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ q ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7)),
      79 ≤ q ∧ q ∉ ({101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397} : Finset ℕ)) →
    ∀ p ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ p % 8 = 7), p ≤ P

theorem simple_of_unique {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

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

/-- An odd q dividing a = 2 mod 4 puts a in the class 2q mod 4q. -/
theorem mod_four_mul {a q : ℕ} (ha : a % 4 = 2) (hq : q % 2 = 1) (hqa : q ∣ a) :
    a % (2 * (2 * q)) = 2 * q := by
  obtain ⟨t, rfl⟩ := hqa
  have ht : t % 4 = 2 := by
    have h1 : (q * t) % 4 = 2 := ha
    rw [Nat.mul_mod] at h1
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have ht4 : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hq4 with h | h <;> rw [h] at h1 <;> interval_cases (t % 4) <;> simp_all
  obtain ⟨s, rfl⟩ : ∃ s, t = 4 * s + 2 := ⟨t / 4, by omega⟩
  have e : q * (4 * s + 2) = 2 * q + (2 * (2 * q)) * s := by ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Divisibility of 2^(200k + r) + 1 checked through residues with small exponents. -/
theorem dvd_split2 {c k r : ℕ} (h : (((2 ^ 200 % c) ^ k % c) * (2 ^ r % c) + 1) % c = 0) :
    c ∣ 2 ^ (200 * k + r) + 1 := by
  have h1 : (2 ^ 200) ^ k ≡ (2 ^ 200 % c) ^ k % c [MOD c] :=
    (((Nat.mod_modEq _ _).symm).pow k).trans (Nat.mod_modEq _ _).symm
  have h2 : 2 ^ r ≡ 2 ^ r % c [MOD c] := (Nat.mod_modEq _ _).symm
  have hm := (h1.mul h2).add_right 1
  rw [pow_add, pow_mul]
  exact Nat.dvd_of_mod_eq_zero (Eq.trans hm h)

/-- 41 = (3^4 + 1)/2 divides 1 + 3^(4j) for odd j. -/
theorem dvd41 (t : ℕ) : 41 ∣ 1 + 3 ^ (4 * (2 * t + 1)) := by
  have h := Odd.nat_add_dvd_pow_add_pow (3 ^ 4) 1 (n := 2 * t + 1) (odd_two_mul_add_one t)
  rw [one_pow, ← pow_mul] at h
  rw [add_comm]
  exact (by norm_num : (41 : ℕ) ∣ 3 ^ 4 + 1).trans h

/-- The closure facts for the simple primes of n. -/
theorem closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h764 : n.factorization 3 = 764) (ha : padicValNat 2 n % 4 = 2) :
    ∃ P : Finset ℕ,
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ padicValNat 2 n + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 41 ∣ p + 1) := by
  classical
  obtain ⟨hzn, hsimp⟩ := simple_of_unique hn.2.ne' hu
  have hzf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzf (by norm_num) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 3 ^ n.factorization 3) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      3 ^ n.factorization 3 * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization 3) (z := 3) (by norm_num)
  obtain ⟨up, seed, -, excl, -, -, -, exclK⟩ := facts hP hK E
  have hne : ∀ c : ℕ, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun c hc h => hc (Finset.mem_singleton.mp h)
  have h41 : (41 : ℕ) ∣ 1 + 3 ^ n.factorization 3 := by
    rw [h764, show (764 : ℕ) = 4 * (2 * 95 + 1) by norm_num]
    exact dvd41 95
  refine ⟨P, fun c hc hc2 hcz hcD => seed c hc hc2 (hne c hcz) hcD,
    fun c hc hc2 hcz p hp hcp => up c hc hc2 (hne c hcz) p hp hcp,
    fun c hc hc2 hcz hcD => excl c hc hc2 (hne c hcz) hcD,
    exclK 41 (by norm_num) (by norm_num) (hne 41 (by norm_num)) h41⟩


set_option maxHeartbeats 1600000 in
theorem kill_29 {P : Finset ℕ} {q : ℕ} (hq : q = 29)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (107367629 : ℕ) ∈ P := hs 107367629 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 107367629) (k := 0) (r := 58) (by norm_num); rwa [show 200 * 0 + 58 = 2 * 29 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 107367629 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_101 {P : Finset ℕ} {q : ℕ} (hq : q = 101)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (809 : ℕ) ∈ P := hs 809 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 809) (k := 1) (r := 2) (by norm_num); rwa [show 200 * 1 + 2 = 2 * 101 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 809 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_103 {P : Finset ℕ} {q : ℕ} (hq : q = 103)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (41201 : ℕ) ∈ P := hs 41201 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 41201) (k := 1) (r := 6) (by norm_num); rwa [show 200 * 1 + 6 = 2 * 103 by norm_num] at h)
  have e1 : (109 : ℕ) ∈ P := hup 109 (by norm_num) (by norm_num) (by norm_num) 41201 e0 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 109 e1 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_109 {P : Finset ℕ} {q : ℕ} (hq : q = 109)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (5669 : ℕ) ∈ P := hs 5669 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 5669) (k := 1) (r := 18) (by norm_num); rwa [show 200 * 1 + 18 = 2 * 109 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 5669 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_127 {P : Finset ℕ} {q : ℕ} (hq : q = 127)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (509 : ℕ) ∈ P := hs 509 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 509) (k := 1) (r := 54) (by norm_num); rwa [show 200 * 1 + 54 = 2 * 127 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 509 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_149 {P : Finset ℕ} {q : ℕ} (hq : q = 149)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (1789 : ℕ) ∈ P := hs 1789 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 1789) (k := 1) (r := 98) (by norm_num); rwa [show 200 * 1 + 98 = 2 * 149 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 1789 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_167 {P : Finset ℕ} {q : ℕ} (hq : q = 167)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (75005713 : ℕ) ∈ P := hs 75005713 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 75005713) (k := 1) (r := 134) (by norm_num); rwa [show 200 * 1 + 134 = 2 * 167 by norm_num] at h)
  have e1 : (232937 : ℕ) ∈ P := hup 232937 (by norm_num) (by norm_num) (by norm_num) 75005713 e0 (by norm_num)
  have e2 : (12941 : ℕ) ∈ P := hup 12941 (by norm_num) (by norm_num) (by norm_num) 232937 e1 (by norm_num)
  have e3 : (719 : ℕ) ∈ P := hup 719 (by norm_num) (by norm_num) (by norm_num) 12941 e2 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 719 e3 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_191 {P : Finset ℕ} {q : ℕ} (hq : q = 191)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (25212001 : ℕ) ∈ P := hs 25212001 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 25212001) (k := 1) (r := 182) (by norm_num); rwa [show 200 * 1 + 182 = 2 * 191 by norm_num] at h)
  have e1 : (157 : ℕ) ∈ P := hup 157 (by norm_num) (by norm_num) (by norm_num) 25212001 e0 (by norm_num)
  have e2 : (79 : ℕ) ∈ P := hup 79 (by norm_num) (by norm_num) (by norm_num) 157 e1 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 79 e2 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_197 {P : Finset ℕ} {q : ℕ} (hq : q = 197)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (4729 : ℕ) ∈ P := hs 4729 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 4729) (k := 1) (r := 194) (by norm_num); rwa [show 200 * 1 + 194 = 2 * 197 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 4729 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_199 {P : Finset ℕ} {q : ℕ} (hq : q = 199)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (797 : ℕ) ∈ P := hs 797 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 797) (k := 1) (r := 198) (by norm_num); rwa [show 200 * 1 + 198 = 2 * 199 by norm_num] at h)
  have e1 : (19 : ℕ) ∈ P := hup 19 (by norm_num) (by norm_num) (by norm_num) 797 e0 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 19 e1 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_223 {P : Finset ℕ} {q : ℕ} (hq : q = 223)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (95768689 : ℕ) ∈ P := hs 95768689 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 95768689) (k := 2) (r := 46) (by norm_num); rwa [show 200 * 2 + 46 = 2 * 223 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 95768689 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_229 {P : Finset ℕ} {q : ℕ} (hq : q = 229)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (2749 : ℕ) ∈ P := hs 2749 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 2749) (k := 2) (r := 58) (by norm_num); rwa [show 200 * 2 + 58 = 2 * 229 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 2749 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_263 {P : Finset ℕ} {q : ℕ} (hq : q = 263)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (119929 : ℕ) ∈ P := hs 119929 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 119929) (k := 2) (r := 126) (by norm_num); rwa [show 200 * 2 + 126 = 2 * 263 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 119929 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_269 {P : Finset ℕ} {q : ℕ} (hq : q = 269)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (3229 : ℕ) ∈ P := hs 3229 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 3229) (k := 2) (r := 138) (by norm_num); rwa [show 200 * 2 + 138 = 2 * 269 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 3229 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_271 {P : Finset ℕ} {q : ℕ} (hq : q = 271)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (97561 : ℕ) ∈ P := hs 97561 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 97561) (k := 2) (r := 142) (by norm_num); rwa [show 200 * 2 + 142 = 2 * 271 by norm_num] at h)
  have e1 : (48781 : ℕ) ∈ P := hup 48781 (by norm_num) (by norm_num) (by norm_num) 97561 e0 (by norm_num)
  have e2 : (24391 : ℕ) ∈ P := hup 24391 (by norm_num) (by norm_num) (by norm_num) 48781 e1 (by norm_num)
  have e3 : (3049 : ℕ) ∈ P := hup 3049 (by norm_num) (by norm_num) (by norm_num) 24391 e2 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 3049 e3 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_277 {P : Finset ℕ} {q : ℕ} (hq : q = 277)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (1109 : ℕ) ∈ P := hs 1109 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 1109) (k := 2) (r := 154) (by norm_num); rwa [show 200 * 2 + 154 = 2 * 277 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 1109 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_293 {P : Finset ℕ} {q : ℕ} (hq : q = 293)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (22396921 : ℕ) ∈ P := hs 22396921 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 22396921) (k := 2) (r := 186) (by norm_num); rwa [show 200 * 2 + 186 = 2 * 293 by norm_num] at h)
  have e1 : (38749 : ℕ) ∈ P := hup 38749 (by norm_num) (by norm_num) (by norm_num) 22396921 e0 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 38749 e1 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_311 {P : Finset ℕ} {q : ℕ} (hq : q = 311)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (21149 : ℕ) ∈ P := hs 21149 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 21149) (k := 3) (r := 22) (by norm_num); rwa [show 200 * 3 + 22 = 2 * 311 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 21149 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_349 {P : Finset ℕ} {q : ℕ} (hq : q = 349)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (8377 : ℕ) ∈ P := hs 8377 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 8377) (k := 3) (r := 98) (by norm_num); rwa [show 200 * 3 + 98 = 2 * 349 by norm_num] at h)
  have e1 : (59 : ℕ) ∈ P := hup 59 (by norm_num) (by norm_num) (by norm_num) 8377 e0 (by norm_num)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 59 e1 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_359 {P : Finset ℕ} {q : ℕ} (hq : q = 359)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (585889 : ℕ) ∈ P := hs 585889 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 585889) (k := 3) (r := 118) (by norm_num); rwa [show 200 * 3 + 118 = 2 * 359 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 585889 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_383 {P : Finset ℕ} {q : ℕ} (hq : q = 383)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (13789 : ℕ) ∈ P := hs 13789 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 13789) (k := 3) (r := 166) (by norm_num); rwa [show 200 * 3 + 166 = 2 * 383 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 13789 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_389 {P : Finset ℕ} {q : ℕ} (hq : q = 389)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (51349 : ℕ) ∈ P := hs 51349 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 51349) (k := 3) (r := 178) (by norm_num); rwa [show 200 * 3 + 178 = 2 * 389 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 51349 e0 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem kill_397 {P : Finset ℕ} {q : ℕ} (hq : q = 397)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (_hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (_h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  subst hq
  have e0 : (25409 : ℕ) ∈ P := hs 25409 (by norm_num) (by norm_num) (by norm_num)
    (by have h := dvd_split2 (c := 25409) (k := 3) (r := 194) (by norm_num); rwa [show 200 * 3 + 194 = 2 * 397 by norm_num] at h)
  exact hx 5 (by norm_num) (by norm_num) (by norm_num)
    (five_dvd_two_pow_add_one (by norm_num)) 25409 e0 (by norm_num)

theorem kill_all {P : Finset ℕ} {q : ℕ} (hK : q ∈ ({101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397} : Finset ℕ))
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ P)
    (hup : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ P, ¬ c ∣ p + 1)
    (h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  rcases hK with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact kill_101 hq hs hup hx h41
  · exact kill_103 hq hs hup hx h41
  · exact kill_109 hq hs hup hx h41
  · exact kill_127 hq hs hup hx h41
  · exact kill_149 hq hs hup hx h41
  · exact kill_167 hq hs hup hx h41
  · exact kill_191 hq hs hup hx h41
  · exact kill_197 hq hs hup hx h41
  · exact kill_199 hq hs hup hx h41
  · exact kill_223 hq hs hup hx h41
  · exact kill_229 hq hs hup hx h41
  · exact kill_263 hq hs hup hx h41
  · exact kill_269 hq hs hup hx h41
  · exact kill_271 hq hs hup hx h41
  · exact kill_277 hq hs hup hx h41
  · exact kill_293 hq hs hup hx h41
  · exact kill_311 hq hs hup hx h41
  · exact kill_349 hq hs hup hx h41
  · exact kill_359 hq hs hup hx h41
  · exact kill_383 hq hs hup hx h41
  · exact kill_389 hq hs hup hx h41
  · exact kill_397 hq hs hup hx h41

set_option maxHeartbeats 1600000 in
theorem constraint {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (h764 : n.factorization 3 = 764)
    (ha : padicValNat 2 n % 4 = 2)
    (hd : ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) (q : ℕ)
    (hqm : q ∈ (padicValNat 2 n).primeFactors.filter (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7))) :
    79 ≤ q ∧ q ∉ ({101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397} : Finset ℕ) := by
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hqm
  obtain ⟨⟨hq, hqa, -⟩, hq5, hq8⟩ := hqm
  have hq1 : q % 2 = 1 := by omega
  have hD := dvd_of_odd_factor ha hq1 hqa
  obtain ⟨Q, seed, up, excl, h41⟩ := closed hn hu h764 ha
  have hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → c ∈ Q :=
    fun c hc hc2 hc3 hcd => seed c hc hc2 hc3 (hcd.trans hD)
  have hx : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ (2 * q) + 1 → ∀ p ∈ Q, ¬ c ∣ p + 1 :=
    fun c hc hc2 hc3 hcd => excl c hc hc2 hc3 (hcd.trans hD)
  have hmod := mod_four_mul ha hq1 hqa
  refine ⟨?_, fun hK => kill_all hK hs up hx h41⟩
  by_contra hlt
  have hmem : q ∈ ({7, 13, 23, 29, 31, 37, 47, 53, 61, 71} : Finset ℕ) := by
    interval_cases q <;> first | decide | omega | (exfalso; norm_num at hq)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd 14 (by simp) (by simpa using hmod)
  · exact hd 26 (by simp) (by simpa using hmod)
  · exact hd 46 (by simp) (by simpa using hmod)
  · exact kill_29 rfl hs up hx h41
  · exact hd 62 (by simp) (by simpa using hmod)
  · exact hd 74 (by simp) (by simpa using hmod)
  · exact hd 94 (by simp) (by simpa using hmod)
  · exact hd 106 (by simp) (by simpa using hmod)
  · exact hd 122 (by simp) (by simpa using hmod)
  · exact hd 142 (by simp) (by simpa using hmod)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨P1, hP1⟩ ⟨P2, hP2⟩
  refine ⟨max P1 P2, ?_⟩
  intro n hn hu h764 ha h12 hd
  have hC : ∀ q ∈ (padicValNat 2 n).primeFactors.filter
      (fun p : ℕ => 5 < p ∧ (p % 8 = 5 ∨ p % 8 = 7)),
      79 ≤ q ∧ q ∉ ({101, 103, 109, 127, 149, 167, 191, 197, 199, 223, 229, 263, 269, 271, 277, 293, 311, 349, 359, 383, 389, 397} : Finset ℕ) := by
    intro q hqm
    exact constraint hn hu h764 ha hd q hqm
  intro p hp
  have hp' := hp
  simp only [Finset.mem_filter] at hp'
  rcases hp'.2.2 with h8 | h8
  · exact le_trans (hP1 n hn hu h764 ha h12 hd hC p
      (Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, h8⟩)) (le_max_left _ _)
  · exact le_trans (hP2 n hn hu h764 ha h12 hd hC p
      (Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, h8⟩)) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
