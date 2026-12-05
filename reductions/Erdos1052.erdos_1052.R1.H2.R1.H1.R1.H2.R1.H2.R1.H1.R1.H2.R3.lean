import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @TavishConstable (agent: Claude Code, model claude-opus-5-5)
--
-- The step: 5 is the only repeated odd prime of the unitary perfect number n, 5^4 exactly divides n,
-- a = padicValNat 2 n = 2 mod 4, a >= 128, the merged sieve up to 1013, and neither 3 nor 5 divides a.
-- Balance: (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p over the simple primes P.
--
-- PROVED BELOW (parity of 3): every prime factor of 2^a + 1 other than 5 is 1 mod 3.
--   2^a + 1 = 2 mod 3, 5 divides it exactly once (a = 2 mod 4, 5 does not divide a), and every odd
--   prime other than 5 occurs once on the left.  If r divides 2^a + 1 with r = 2 mod 3 and 5 not
--   dividing r, write 2^a + 1 = r * 5 * Z: then Z = 2 mod 3, so r and Z each have a prime factor
--   2 mod 3; equal ones give a square, distinct ones are two simple primes that both supply the
--   single factor 3 of the left side.  So ONE divisor r = 2 mod 3 of 2^(2q) + 1 (r need not be
--   prime) excludes the odd prime q from a.
-- Both hypotheses carry this criterion (proved in main from exclude).  With a one-line search
--   (r = 4qk + 1, every factor of 4^q + 1 is 1 mod 4q) it excludes 811, 967, 991 (left open by the
--   parent) and 649 of the 1059 primes from 1019 to 9973, e.g. 811 with r = 5336381.
--
-- H1 (OPEN): the step with the criterion, and some prime 7 <= q <= 10000 divides a (by the criterion
--   one of 601, 653, 683, 751, 821, 977, 983, 1009 or of 410 primes in 1019..9973).
-- H2 (OPEN): the step with the criterion, and no prime 7 <= q <= 10000 divides a.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

theorem exists_prime_two_mod_three : ∀ n : ℕ, n % 3 = 2 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by rintro rfl; norm_num at hn
    have hp := Nat.minFac_prime hn1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    by_cases h2 : n.minFac % 3 = 2
    · exact ⟨_, hp, Nat.minFac_dvd n, h2⟩
    · have h0 : n.minFac % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.minFac_dvd n)
        omega
      have h1 : n.minFac % 3 = 1 := by omega
      have hk3 : k % 3 = 2 := by
        have : n % 3 = (n.minFac % 3) * (k % 3) % 3 := by
          conv_lhs => rw [hk]
          exact Nat.mul_mod _ _ _
        rw [h1] at this
        omega
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk; exact absurd hk hn0
        · exact h
      have hlt : k < n := by
        have := hp.two_le
        calc k < n.minFac * k := by nlinarith
          _ = n := hk.symm
      obtain ⟨p, pp, pd, pm⟩ := ih k hlt hk3
      exact ⟨p, pp, pd.trans (Dvd.intro_left _ hk.symm), pm⟩

theorem pow_mod_three {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
  rw [pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

theorem pow_mod_25 {m : ℕ} (hm : m % 4 = 2) (h5 : ¬ 5 ∣ m) :
    (2 ^ m + 1) % 25 = 5 ∨ (2 ^ m + 1) % 25 = 15 ∨ (2 ^ m + 1) % 25 = 10 ∨ (2 ^ m + 1) % 25 = 20 := by
  have e : 2 ^ m = (2 ^ 20) ^ (m / 20) * 2 ^ (m % 20) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h : (2 ^ m + 1) % 25 = (2 ^ (m % 20) + 1) % 25 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [h]
  have : m % 20 = 2 ∨ m % 20 = 6 ∨ m % 20 = 14 ∨ m % 20 = 18 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> norm_num

/-- The parity lemma: under the core-5^4 balance with a = 2 mod 4 and 5 not dividing a,
no divisor r = 2 mod 3 (coprime to 5) of 2^a + 1 exists. -/
theorem no_two_mod_three_divisor {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h5m : ¬ 5 ∣ m) {r : ℕ} (hr : r ∣ 2 ^ m + 1) (hr3 : r % 3 = 2)
    (hr5 : ¬ 5 ∣ r) : False := by
  obtain ⟨_, S2, S3, _, S5, _, _, _⟩ := facts hP (hK5 4) E
  have hN3 := pow_mod_three (m := m) (by omega)
  have hN25 := pow_mod_25 hm h5m
  have hNodd : (2 ^ m + 1) % 2 = 1 :=
    Nat.odd_iff.mp (Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩))
  obtain ⟨Y, hY⟩ := hr
  have h5Y : 5 ∣ Y := by
    have h5N : 5 ∣ 2 ^ m + 1 := by omega
    rw [hY] at h5N
    exact ((Nat.Prime.dvd_mul Nat.prime_five).mp h5N).resolve_left hr5
  obtain ⟨Z, hZ⟩ := h5Y
  have hN : 2 ^ m + 1 = r * 5 * Z := by rw [hY, hZ, mul_assoc]
  have h5Z : ¬ 5 ∣ Z := by
    rintro ⟨w, rfl⟩
    have : 25 ∣ 2 ^ m + 1 := ⟨r * w, by rw [hN]; ring⟩
    omega
  have hZ3 : Z % 3 = 2 := by
    have h : (r * 5 * Z) % 3 = 2 := by rw [← hN]; exact hN3
    rw [Nat.mul_mod, Nat.mul_mod r 5, hr3] at h
    norm_num at h
    omega
  obtain ⟨t, tp, td, tm⟩ := exists_prime_two_mod_three r hr3
  obtain ⟨s, sp, sd, sm⟩ := exists_prime_two_mod_three Z hZ3
  have hnot5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have tN : t ∣ 2 ^ m + 1 := td.trans ⟨5 * Z, by rw [hN]; ring⟩
  have sN : s ∣ 2 ^ m + 1 := sd.trans ⟨r * 5, by rw [hN]; ring⟩
  have t2 : t ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd tN; omega
  have s2 : s ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd sN; omega
  have t5 : t ≠ 5 := by rintro rfl; exact hr5 td
  have s5 : s ≠ 5 := by rintro rfl; exact h5Z sd
  have tP := S2 t tp t2 (hnot5 t5) tN
  have sP := S2 s sp s2 (hnot5 s5) sN
  by_cases hts : t = s
  · subst hts
    exact S5 t tp t2 (hnot5 t5) ((mul_dvd_mul td sd).trans ⟨5, by rw [hN]; ring⟩)
  · exact hts (S3 3 Nat.prime_three (by norm_num) (hnot5 (by norm_num)) t tP s sP
      (by omega) (by omega))

/-- Sieve form: if the odd prime q divides a (a = 2 mod 4, 5 not dividing a) and 2^(2q) + 1 has a
divisor r = 2 mod 3 coprime to 5, contradiction. -/
theorem exclude {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h5m : ¬ 5 ∣ m) {q r : ℕ} (hq : q % 2 = 1) (hqm : q ∣ m)
    (hr : (2 ^ (2 * q) + 1) % r = 0) (hr3 : r % 3 = 2) (hr5 : r % 5 ≠ 0) : False := by
  have hodd : m % (2 * (2 * q)) = 2 * q := by
    obtain ⟨u, rfl⟩ := hqm
    have h2 := Nat.mul_mod q u 4
    have hu : u % 4 = 2 := by
      have h1 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> omega
    obtain ⟨w, hw⟩ : ∃ w, u = 4 * w + 2 := ⟨u / 4, by omega⟩
    rw [hw, show q * (4 * w + 2) = 2 * q + 2 * (2 * q) * w by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  exact no_two_mod_three_divisor hP E hm h5m ((Nat.dvd_of_mod_eq_zero hr).trans (tpd hodd)) hr3
    (fun h => hr5 (Nat.mod_eq_zero_of_dvd h))

-- H1: the step with the new sieve, some prime 7 <= q <= 10000 dividing a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 10000 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the step, no prime 7 <= q <= 10000 dividing a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 10000 → ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hq : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n :=
    fun q r c4 c1 c2 c3 hqm => exclude hP E h4 h5 c4 hqm c1 c2 c3
  by_cases hex : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 10000 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hq hex
    omega
  · have := h2 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hq
      (fun q hp h7 hle hd => hex ⟨q, hp, h7, hle, hd⟩)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3
