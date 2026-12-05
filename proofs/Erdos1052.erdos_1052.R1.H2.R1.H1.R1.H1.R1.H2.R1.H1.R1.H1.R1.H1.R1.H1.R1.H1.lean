import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 11, a = padicValNat 2 n is
-- odd and divisible by 3, and some prime q <= 3793 other than 3 divides a; by the hypotheses of the step q is one
-- of 212 listed primes (the survivors of the sieve of the defining reduction).  Every such class is impossible,
-- so the bound A = 0 works.
--
-- Balance equation (P = the simple odd primes of n):
--   (2^a + 1) (1 + 3^11) prod_P (p + 1) = 2^(a+1) 3^11 prod_P p.
-- Every odd prime other than 3 dividing the left side is in P and divides the left side exactly once (lemma facts
-- of the parent file).  Base chain: 67, 661 | 1 + 3^11, 17 | 67 + 1, 331 | 661 + 1, 83 | 331 + 1, 7 | 83 + 1.
-- As a is odd and 3 q | a, a is an odd multiple of 3 q, so 2^(3q) + 1 divides 2^a + 1 (the sieve of the defining
-- reduction only used 2^q + 1 and primes below 4.3 * 10^7).  For 211 of the 212 primes q a prime factor of
-- 2^(3q) + 1 starts a chain of forced simple primes that ends in a prime with two sources or in a square
-- dividing some p + 1; the comment on each case names the contradiction.  The prime factors of 2^(3q) + 1 that
-- are used were found by trial division or read from factordb.com; each divisibility is checked in ZMod
-- (reduce_mod_char), and the primes above 4 * 10^7 are certified by the Lucas test (lucas_primality, Section 2;
-- the factorizations of p - 1 were computed for this file).  For q = 2791 no usable factor is known beyond
-- 16747, and the class is closed by a weight bound instead (Section 1).

namespace S13E1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one master_gen mersenne_bound one_add_le_B two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- Modular powers by windows of 16 bits: wpe p a n e = a ^ e % p when e < 65536 ^ n (wpe_eq).
-- The kernel evaluates it on numerals, so the Lucas certificates below carry no proof terms for the arithmetic.
def wpe (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | n + 1, e => (wpe p a n (e / 65536)) ^ 65536 % p * (a ^ (e % 65536) % p) % p

theorem wpe_eq (p a : ℕ) : ∀ n e : ℕ, e < 65536 ^ n → wpe p a n e = a ^ e % p := by
  intro n
  induction n with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    show 1 % p = a ^ 0 % p
    rw [pow_zero]
  | succ n ih =>
    intro e he
    show (wpe p a n (e / 65536)) ^ 65536 % p * (a ^ (e % 65536) % p) % p = a ^ e % p
    have hlt : e / 65536 < 65536 ^ n := by
      rw [pow_succ] at he
      omega
    rw [ih (e / 65536) hlt]
    have he2 : a ^ e = (a ^ (e / 65536)) ^ 65536 * a ^ (e % 65536) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [he2, Nat.mul_mod ((a ^ (e / 65536)) ^ 65536) (a ^ (e % 65536)) p,
      Nat.pow_mod (a ^ (e / 65536)) 65536 p]

-- Lucas test (lucas_primality) with the powers computed by wpe.  hc is the numerical part of the certificate
-- of p: base a, fs the primes of p - 1 (p - 1 divides fs.prod ^ K); it is decided by the kernel.
theorem lucas_w (p a n K : ℕ) (fs : List ℕ)
    (hc : 1 < p ∧ p ≤ 65536 ^ n ∧ p - 1 ∣ fs.prod ^ K ∧ wpe p a n (p - 1) = 1 ∧
      ∀ f ∈ fs, wpe p a n ((p - 1) / f) ≠ 1)
    (hf : ∀ f ∈ fs, f.Prime) : p.Prime := by
  obtain ⟨hp1, hF, hdiv, h1, h2⟩ := hc
  have hlt : p - 1 < 65536 ^ n := by omega
  have key : ∀ e : ℕ, e < 65536 ^ n → ((a : ZMod p) ^ e = 1 ↔ wpe p a n e = 1) := by
    intro e he
    rw [wpe_eq p a n e he]
    constructor
    · intro h
      have h' : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast
        exact h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      rwa [Nat.mod_eq_of_lt hp1] at h'
    · intro h
      have h' : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hp1]
      push_cast at h'
      exact h'
  refine lucas_primality p (a : ZMod p) ((key _ hlt).mpr h1) (fun q hq hqd => ?_)
  have hq2 : q ∣ fs.prod := hq.dvd_of_dvd_pow (hqd.trans hdiv)
  obtain ⟨f, hfm, hqf⟩ := (Prime.dvd_prod_iff hq.prime).mp hq2
  have hqf' : q = f := (Nat.prime_dvd_prime_iff_eq hq (hf f hfm)).mp hqf
  subst hqf'
  have hlt' : (p - 1) / q < 65536 ^ n := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  exact fun h => h2 q hfm ((key _ hlt').mp h)

theorem pc {f : ℕ} {l : List ℕ} (h : f.Prime) (t : ∀ x ∈ l, x.Prime) : ∀ x ∈ f :: l, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t x hx

theorem pn : ∀ x ∈ ([] : List ℕ), x.Prime := by
  intro x hx
  cases hx

-- q divides 2^d + 1 when 2^d = q - 1 in ZMod q (as w8_zmod in the defining reduction).
theorem zm {d q : ℕ} (hq : 0 < q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q)) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h, ← Nat.cast_add_one, Nat.sub_add_cancel hq, ZMod.natCast_self]

-- An odd number a is an odd multiple of each of its divisors.
theorem odd_mul_of_dvd {a d : ℕ} (ha : a % 2 = 1) (hd : d ∣ a) : a % (2 * d) = d := by
  obtain ⟨k, hk⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.zero_mul] at hk
      omega
    · exact h0
  have hk2 : k % 2 = 1 := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      have : a = 2 * (d * j) := by rw [hk, hj]; ring
      omega
    · omega
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have h3 : a = d + 2 * d * j := by rw [hk, hj]; ring
  rw [h3, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

-- Section 1. The class q = 2791 (a an odd multiple of 8373) by a weight bound.
-- The only prime factor of 2^8373 + 1 that is known, besides 3, is 16747 (the cofactors of 840 and 1676 digits
-- are composite with no known factor).  16747 + 1 = 4 * 53 * 79 forces the simple primes 53, 79 and 5, which
-- use four of the six factors of 3 left by 17 and 83 and by 9 | 2^a + 1.  Stripping the ten forced primes
-- {5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} leaves
--   (2^a + 1) * 2^21 * prod (p + 1) = 2^(a+1) * 3^4 * 16747 * prod p
-- with at most two more factors of 3 among the p + 1, and Graham's path weights (master_gen of the parent
-- file, with the chains 11 <- 43 <- 257, 23 <- 137 <- 547, 31 <- 61 <- 487, 127 <- 761) bound the left side:
--   (2^21 / (81 * 16747)) * (108 / 91) * (256 / 243) * (96 / 95) * (2048 / 2047) * (4097 / 4096) < 2.
-- (Leaves q with 3 | q + 1: at most two factors of 3 are left, the leaves up to 100 are 11, 23, 47, 71 and
-- every larger one weighs at most 51/50 per factor of 3, so their product is at most 108/91 = w(11) w(23).)
-- The lemmas w_strip, w_budget, w_small and the structure of w_kill follow the merged reduction
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.lean (exponent 13, a = 8 mod 16),
-- adapted to exponent 11 and to this forced set.

section W2791

open Finset

theorem w_forced {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h : m % (2 * 8373) = 8373) :
    ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ) ⊆ P ∧
      ∀ r ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ),
        ∀ q ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), ¬ r ∣ q + 1 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, _, S7, S8⟩ := facts hP hK E
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have q16747 : 16747 ∣ 2 ^ 8373 + 1 := by apply zm (by norm_num); push_cast; reduce_mod_char
  have h16747 : 16747 ∣ 2 ^ m + 1 := q16747.trans hd
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 (by norm_num)
  have g16747 : 16747 ∈ P := S2 16747 (by norm_num) (by norm_num) (hnz (by norm_num)) h16747
  have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 16747 g16747 (by norm_num)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 16747 g16747 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 79 g79 (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨g5, g7, g17, g53, g67, g79, g83, g331, g661, g16747⟩
  · intro r hr q hq hd'
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq' := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 79 g79 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 83 g83 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 67 g67 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 53 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 16747 g16747 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · exact S8 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hd'
    · have hq' := S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 16747 g16747 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 83 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 331 g331 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · have hq' := S3 331 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP 661 g661 hd' (by norm_num); rw [hq'] at hqF; exact hqF (by decide)
    · exact S8 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) q hqP hd'
    · exact S4 16747 (by norm_num) (by norm_num) (hnz (by norm_num)) h16747 q hqP hd'

theorem w_strip {a : ℕ} {P : Finset ℕ}
    (hF : ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ) ⊆ P)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 2097152 * ∏ p ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), (p + 1) =
      2 ^ (a + 1) * 1356507 * ∏ p ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hL : (1 + 3 ^ 11) * ∏ p ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), (p + 1) =
      2097152 * 6629046386628092805 := by decide
  have hR : 3 ^ 11 * ∏ p ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), p =
      1356507 * 6629046386628092805 := by decide
  have hbal' : (2 ^ a + 1) * ((1 + 3 ^ 11) * ∏ p ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), (p + 1)) *
      ∏ p ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), (p + 1) =
      2 ^ (a + 1) * (3 ^ 11 * ∏ p ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), p) *
      ∏ p ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), p := by
    nlinarith only [hbal]
  rw [hL, hR] at hbal'
  nlinarith only [hbal']

theorem w_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3) (h9 : 9 ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * 2097152 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 1356507 * ∏ p ∈ Q, p) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 2 := by
  have dn : 9 * ∏ p ∈ Q, (p + 1) ∣ 2 ^ (a + 1) * 1356507 * ∏ p ∈ Q, p := by
    rw [← E]
    exact (mul_dvd_mul_right h9 _).trans ⟨2097152, by ring⟩
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have hpd : (∏ p ∈ Q, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr hd
  have h90 : (9 : ℕ) ≠ 0 := by norm_num
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero h90 hpd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 1356507 3 = 4 := by decide +kernel
  have hnine : Nat.factorization 9 3 = 2 := by decide +kernel
  rw [Nat.factorization_mul h90 hpd, Finsupp.add_apply, Nat.factorization_prod_apply hd,
      Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel, hnine] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [hz] at v
  omega

theorem w_standard_decreasing {p k : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    ((p : ℚ) + 1) / (p - 1) ≤ ((k : ℚ) + 1) / (k - 1) := by
  have h1 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℚ) ≤ p := by exact_mod_cast hkp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem w_small_fin : ∀ q : Fin 101, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 → q.val ≠ 53 →
    3 ∣ q.val + 1 → q.val + 1 ∣ 373248 →
    q.val ∈ ({11, 23, 47, 71} : Finset ℕ) := by decide +kernel

theorem w_small {q : ℕ} (h : q ≤ 100) (hp : q.Prime) (h2 : q ≠ 2)
    (h5 : q ≠ 5) (h17 : q ≠ 17) (h53 : q ≠ 53)
    (hd : 3 ∣ q + 1) (hfac : ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    q ∈ ({11, 23, 47, 71} : Finset ℕ) := by
  have hdvd : q + 1 ∣ 2 ^ 9 * 3 ^ 6 := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by decide)]
    intro r
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    by_cases hr2 : r = 2
    · subst hr2
      have hpow : 2 ^ (q + 1).factorization 2 ≤ 401 :=
        (Nat.ordProj_le 2 (by omega)).trans (by omega)
      have hle : (q + 1).factorization 2 ≤ 9 := by
        by_contra hgt
        have h10 : 2 ^ 10 ≤ 2 ^ (q + 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [Nat.factorization_pow_self Nat.prime_two]
      omega
    · by_cases hr3 : r = 3
      · subst hr3
        have hpow : 3 ^ (q + 1).factorization 3 ≤ 401 :=
          (Nat.ordProj_le 3 (by omega)).trans (by omega)
        have hle : (q + 1).factorization 3 ≤ 6 := by
          by_contra hgt
          have h7 : 3 ^ 7 ≤ 3 ^ (q + 1).factorization 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [Nat.factorization_pow_self Nat.prime_three]
        omega
      · have hrpf : r ∉ (q + 1).primeFactors := fun hmem => by
          rcases hfac r hmem with rfl | rfl <;> contradiction
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hrpf
        rw [hrpf]
        exact Nat.zero_le _
  exact w_small_fin ⟨q, by omega⟩ hp h2 h5 h17 h53 hd (by simpa using hdvd)

theorem w_small_product : ∀ S ∈ ({11, 23, 47, 71} : Finset ℕ).powerset,
    (∑ q ∈ S, (q + 1).factorization 3 ≤ 2) →
    (∏ q ∈ S, (if q = 11 then (9 / 8 : ℚ)
      else if q = 23 then (96 / 91 : ℚ)
      else if q = 47 then (24 / 23 : ℚ)
      else if q = 71 then (36 / 35 : ℚ)
      else 1)) * (51 / 50 : ℚ) ^ (2 - ∑ q ∈ S, (q + 1).factorization 3) ≤
      (108 / 91 : ℚ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w_kill {a : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a) (h9 : 9 ∣ 2 ^ a + 1)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hF : ∀ r ∈ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ),
      ∀ q ∈ Q, ¬ r ∣ q + 1)
    (hn5 : 5 ∉ Q) (hn7 : 7 ∉ Q) (hn17 : 17 ∉ Q) (hn53 : 53 ∉ Q)
    (E : (2 ^ a + 1) * 2097152 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 1356507 * ∏ p ∈ Q, p) :
    False := by
  let w : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 7 then 1 else
    if p = 11 then (9 / 8 : ℚ) else
    if p = 23 then (96 / 91 : ℚ) else
    if p = 31 then (256 / 243 : ℚ) else
    if p = 43 then (33 / 32 : ℚ) else
    if p = 61 then (248 / 243 : ℚ) else
    if p = 127 then (96 / 95 : ℚ) else
    if p = 137 then (92 / 91 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hw_bounds : ∀ p ∈ Q, 1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpp := (hQ p hp).1
    have hp3 := (hQ p hp).2.2
    have hp7 : p ≠ 7 := fun h => hn7 (h ▸ hp)
    have hlow := one_add_le_B hpp.two_le
    by_cases h11 : p = 11
    · subst h11
      norm_num [w]
    by_cases h23 : p = 23
    · subst h23
      norm_num [w]
    by_cases h31 : p = 31
    · subst h31
      norm_num [w]
    by_cases h43 : p = 43
    · subst h43
      norm_num [w]
    by_cases h61 : p = 61
    · subst h61
      norm_num [w]
    by_cases h127 : p = 127
    · subst h127
      norm_num [w]
    by_cases h137 : p = 137
    · subst h137
      norm_num [w]
    have hw_eq : w p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      dsimp only [w]
      simp [hp3, hp7, h11, h23, h31, h43, h61, h127, h137]
    rw [hw_eq]
    exact ⟨hlow, le_rfl⟩
  have hstep : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3, 16747} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hd _ hne
    have hpp := (hQ p hp).1
    have hc3 := (hQ c hc).2.2
    have hup := (hw_bounds p hp).2
    have hc_not7 : c ≠ 7 := fun h => hn7 (h ▸ hc)
    by_cases hc11 : c = 11
    · subst c
      by_cases hbig : 65 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (33 / 32 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 65) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((11 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 5 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 10 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 21 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 32 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 43 := by omega
          norm_num [w]
        · obtain rfl : p = 54 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc23 : c = 23
    · subst c
      by_cases hbig : 183 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (92 / 91 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 183) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((23 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 7 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 22 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 45 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 68 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 91 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 114 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 137 := by omega
          norm_num [w]
        · obtain rfl : p = 160 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc31 : c = 31
    · subst c
      by_cases hbig : 99 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (50 / 49 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 99) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((31 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 3 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 30 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 61 := by omega
          norm_num [w]
        · obtain rfl : p = 92 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc43 : c = 43
    · subst c
      by_cases hbig : 257 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (129 / 128 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 257) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((43 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 5 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 42 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 85 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 128 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 171 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 214 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc61 : c = 61
    · subst c
      by_cases hbig : 487 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (244 / 243 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 487) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((61 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 7 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 60 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 121 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 182 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 243 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 304 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 365 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 426 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc127 : c = 127
    · subst c
      by_cases hbig : 761 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (381 / 380 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 761) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((127 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 5 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 126 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 253 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 380 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 507 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 634 := by omega
          exact absurd hpp (by norm_num)
    by_cases hc137 : c = 137
    · subst c
      by_cases hbig : 547 ≤ p
      · have hle : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (274 / 273 : ℚ) := by
          simpa using (w_standard_decreasing (by decide : 2 ≤ 547) hbig).trans (by norm_num)
        have hpos : (0 : ℚ) ≤ 1 + 1 / ((137 : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hup.trans hle) hpos).trans (by dsimp only [w]; norm_num)
      · obtain ⟨j, hj⟩ := hd
        have hjlt : j ≤ 3 := by omega
        interval_cases j
        · exact absurd hj (by omega)
        · obtain rfl : p = 136 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 273 := by omega
          exact absurd hpp (by norm_num)
        · obtain rfl : p = 410 := by omega
          exact absurd hpp (by norm_num)
    exact False.elim (hne (by
      dsimp only [w]
      simp [hc3, hc_not7, hc11, hc23, hc31, hc43, hc61, hc127, hc137]))
  have bk : ∀ c : ℕ, c.Prime → c ∣ 1356507 → c ∈ ({3, 16747} : Finset ℕ) := by
    intro c hcp hcd
    have heq : (1356507 : ℕ) = 3 ^ 4 * 16747 := by decide
    rw [heq] at hcd
    rcases (Nat.Prime.dvd_mul hcp).mp hcd with h | h
    · have hc3 : c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num) c hcp h
      rw [Finset.mem_singleton.mp hc3]
      decide
    · have hc16747 := (Nat.prime_dvd_prime_iff_eq hcp (by norm_num : Nat.Prime 16747)).mp h
      rw [hc16747]
      decide
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk
    (by decide) E w hw_bounds hstep
  let L2 := L.filter (fun q => 3 ∣ q + 1)
  let L1 := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : (∏ q ∈ L2, w q) * (∏ q ∈ L1, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) w
  have hm_L1 : ∀ q ∈ L1, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have hmem := hleaf q hqL c hcp hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hnd hcd
    · exact hF 16747 (by simp) q (hLP hqL) hcd
  have hM_bound : ∏ q ∈ L1, w q ≤ (w 3 * w 7 * w 31 * w 127) * (2048 / 2047) :=
    mersenne_bound w L1 (fun q hq => (hQ q (hLP (Finset.mem_filter.mp hq).1)).1) hm_L1
      (fun q hq => by
        have hqQ := hLP (Finset.mem_filter.mp hq).1
        have hpos : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        exact ⟨lt_of_lt_of_le (by linarith) (hw_bounds q hqQ).1, (hw_bounds q hqQ).2⟩)
      (by norm_num [w])
  have hL2Q : L2 ⊆ Q := (Finset.filter_subset _ _).trans hLP
  have hfac_L2 : ∀ q ∈ L2, ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3 := by
    intro q hq r hr
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · right
      have hmem := hleaf q (Finset.mem_filter.mp hq).1 r
        (Nat.prime_of_mem_primeFactors hr) hr2 (Nat.dvd_of_mem_primeFactors hr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · exact False.elim (hF 16747 (by simp) q (hL2Q hq) (Nat.dvd_of_mem_primeFactors hr))
  let L2s := L2.filter (fun q => q ≤ 100)
  let L2l := L2.filter (fun q => ¬ q ≤ 100)
  have hL2_split : (∏ q ∈ L2s, w q) * (∏ q ∈ L2l, w q) = ∏ q ∈ L2, w q :=
    Finset.prod_filter_mul_prod_filter_not L2 (fun q => q ≤ 100) w
  have hL2s_sub : L2s ⊆ ({11, 23, 47, 71} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqL2, hq400⟩ := Finset.mem_filter.mp hq
    have hqQ := hL2Q hqL2
    exact w_small hq400 (hQ q hqQ).1 (hQ q hqQ).2.1
      (fun h => hn5 (h ▸ hqQ)) (fun h => hn17 (h ▸ hqQ)) (fun h => hn53 (h ▸ hqQ))
      (Finset.mem_filter.mp hqL2).2 (hfac_L2 q hqL2)
  have htb := w_budget (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2⟩) h9 E
  have hdisj : Disjoint L2s L2l := Finset.disjoint_filter.mpr (fun _ _ h hn => hn h)
  have hL2sl_sub : L2s ∪ L2l ⊆ Q :=
    Finset.union_subset ((Finset.filter_subset _ _).trans hL2Q)
      ((Finset.filter_subset _ _).trans hL2Q)
  have hsum_both : (∑ q ∈ L2s, (q + 1).factorization 3) +
      ∑ q ∈ L2l, (q + 1).factorization 3 ≤ 2 := by
    rw [← Finset.sum_union hdisj]
    exact (Finset.sum_le_sum_of_subset hL2sl_sub).trans htb
  have hL2l_bound : ∏ q ∈ L2l, w q ≤
      (51 / 50 : ℚ) ^ (2 - ∑ q ∈ L2s, (q + 1).factorization 3) := by
    have hle_each : ∀ q ∈ L2l, w q ≤ (51 / 50 : ℚ) ^ ((q + 1).factorization 3) := by
      intro q hq
      obtain ⟨hqL2, hqgt⟩ := Finset.mem_filter.mp hq
      have h101 : 101 ≤ q := Nat.lt_of_not_ge hqgt
      have hqQ := hL2Q hqL2
      have h3q := (Finset.mem_filter.mp hqL2).2
      have hup := (hw_bounds q hqQ).2
      have hstd : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (51 / 50 : ℚ) := by
        simpa using (w_standard_decreasing (by decide : 2 ≤ 101) h101).trans (by norm_num)
      have hv1 : 1 ≤ (q + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by omega) h3q
      exact (hup.trans hstd).trans (le_self_pow₀ (by norm_num) (by omega))
    have hprod_le : ∏ q ∈ L2l, w q ≤ ∏ q ∈ L2l, (51 / 50 : ℚ) ^ ((q + 1).factorization 3) :=
      Finset.prod_le_prod (fun q hq => by
        have hqQ := hL2Q (Finset.mem_filter.mp hq).1
        exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1)
        hle_each
    rw [Finset.prod_pow_eq_pow_sum] at hprod_le
    exact hprod_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hL2s_eq : ∏ q ∈ L2s, w q = ∏ q ∈ L2s,
      (if q = 11 then (9 / 8 : ℚ)
      else if q = 23 then (96 / 91 : ℚ)
      else if q = 47 then (24 / 23 : ℚ)
      else if q = 71 then (36 / 35 : ℚ)
      else 1) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hmem := hL2s_sub hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num [w]
  have hL2_bound : ∏ q ∈ L2, w q ≤ (108 / 91 : ℚ) := by
    rw [← hL2_split]
    have hL2s_nonneg : (0 : ℚ) ≤ ∏ q ∈ L2s, w q := Finset.prod_nonneg fun q hq => by
      have hqQ := hL2Q (Finset.mem_filter.mp hq).1
      exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
    calc (∏ q ∈ L2s, w q) * (∏ q ∈ L2l, w q)
        ≤ (∏ q ∈ L2s, w q) * (51 / 50 : ℚ) ^ (2 - ∑ q ∈ L2s, (q + 1).factorization 3) :=
          mul_le_mul_of_nonneg_left hL2l_bound hL2s_nonneg
      _ ≤ (108 / 91 : ℚ) := by
          rw [hL2s_eq]
          exact w_small_product L2s (Finset.mem_powerset.mpr hL2s_sub) (by omega)
  have hL1_nonneg : (0 : ℚ) ≤ ∏ q ∈ L1, w q := Finset.prod_nonneg fun q hq => by
    have hqQ := hLP (Finset.mem_filter.mp hq).1
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
  have hL2_nonneg : (0 : ℚ) ≤ ∏ q ∈ L2, w q := Finset.prod_nonneg fun q hq => by
    have hqQ := hL2Q hq
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (q : ℚ)).trans (hw_bounds q hqQ).1
  have hpow : (2 : ℚ) ^ 12 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha_ub : 1 + 1 / (2 : ℚ) ^ a ≤ (4097 / 4096 : ℚ) := by
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 12 := one_div_le_one_div_of_le (by positivity) hpow
    norm_num at this ⊢
    linarith
  have hw_mersenne : (w 3 * w 7 * w 31 * w 127) * (2048 / 2047) =
      (256 / 243 : ℚ) * (96 / 95) * (2048 / 2047) := by
    norm_num [w]
  rw [hw_mersenne] at hM_bound
  have hupper : (1 + 1 / (2 : ℚ) ^ a) * (2097152 / 1356507 : ℚ) * ∏ q ∈ L, w q < 2 := by
    rw [← hsplit]
    calc (1 + 1 / (2 : ℚ) ^ a) * (2097152 / 1356507 : ℚ) * ((∏ q ∈ L2, w q) * ∏ q ∈ L1, w q)
        ≤ (4097 / 4096 : ℚ) * (2097152 / 1356507 : ℚ) *
            ((108 / 91 : ℚ) * ((256 / 243 : ℚ) * (96 / 95) * (2048 / 2047))) := by
          gcongr
      _ < 2 := by norm_num
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * (2097152 / 1356507 : ℚ) * ∏ q ∈ L, w q := by
    simpa using hmain
  linarith

theorem kill2791 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h : m % (2 * 8373) = 8373) : False := by
  obtain ⟨hFsub, hFsat⟩ := w_forced hP E h
  have E' := w_strip hFsub E
  have h9 : 9 ∣ 2 ^ m + 1 := by
    have h3 : m % (2 * 3) = 3 := by omega
    have h9' := two_pow_add_one_dvd_of_odd_mul h3
    norm_num at h9'
    exact h9'
  have hQ : ∀ q ∈ P \ ({5, 7, 17, 53, 67, 79, 83, 331, 661, 16747} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q hq
    have hqP := Finset.sdiff_subset hq
    exact ⟨(hP q hqP).1, (hP q hqP).2, fun h3 => h3P (h3 ▸ hqP)⟩
  exact w_kill (by omega) h9 hQ hFsat
    (fun h5 => (Finset.mem_sdiff.mp h5).2 (by decide))
    (fun h7 => (Finset.mem_sdiff.mp h7).2 (by decide))
    (fun h17 => (Finset.mem_sdiff.mp h17).2 (by decide))
    (fun h53 => (Finset.mem_sdiff.mp h53).2 (by decide)) E'

end W2791


-- (The certificates pr_<p> are declared with def rather than theorem, so that Lean elaborates them one
-- after another; this only lowers the memory needed to check the file.)

-- Section 2. Primality: the primes below 10^5 that are used, by norm_num; the larger ones by Lucas
-- certificates (lucas_primality through lucas_w; the numerical part is decided by the kernel).

theorem s2 : Nat.Prime 2 := by norm_num
theorem s3 : Nat.Prime 3 := by norm_num
theorem s5 : Nat.Prime 5 := by norm_num
theorem s7 : Nat.Prime 7 := by norm_num
theorem s11 : Nat.Prime 11 := by norm_num
theorem s13 : Nat.Prime 13 := by norm_num
theorem s17 : Nat.Prime 17 := by norm_num
theorem s19 : Nat.Prime 19 := by norm_num
theorem s23 : Nat.Prime 23 := by norm_num
theorem s29 : Nat.Prime 29 := by norm_num
theorem s31 : Nat.Prime 31 := by norm_num
theorem s37 : Nat.Prime 37 := by norm_num
theorem s41 : Nat.Prime 41 := by norm_num
theorem s43 : Nat.Prime 43 := by norm_num
theorem s47 : Nat.Prime 47 := by norm_num
theorem s53 : Nat.Prime 53 := by norm_num
theorem s59 : Nat.Prime 59 := by norm_num
theorem s61 : Nat.Prime 61 := by norm_num
theorem s67 : Nat.Prime 67 := by norm_num
theorem s71 : Nat.Prime 71 := by norm_num
theorem s73 : Nat.Prime 73 := by norm_num
theorem s79 : Nat.Prime 79 := by norm_num
theorem s83 : Nat.Prime 83 := by norm_num
theorem s89 : Nat.Prime 89 := by norm_num
theorem s97 : Nat.Prime 97 := by norm_num
theorem s101 : Nat.Prime 101 := by norm_num
theorem s103 : Nat.Prime 103 := by norm_num
theorem s107 : Nat.Prime 107 := by norm_num
theorem s109 : Nat.Prime 109 := by norm_num
theorem s113 : Nat.Prime 113 := by norm_num
theorem s127 : Nat.Prime 127 := by norm_num
theorem s131 : Nat.Prime 131 := by norm_num
theorem s137 : Nat.Prime 137 := by norm_num
theorem s139 : Nat.Prime 139 := by norm_num
theorem s149 : Nat.Prime 149 := by norm_num
theorem s151 : Nat.Prime 151 := by norm_num
theorem s157 : Nat.Prime 157 := by norm_num
theorem s163 : Nat.Prime 163 := by norm_num
theorem s167 : Nat.Prime 167 := by norm_num
theorem s173 : Nat.Prime 173 := by norm_num
theorem s179 : Nat.Prime 179 := by norm_num
theorem s181 : Nat.Prime 181 := by norm_num
theorem s191 : Nat.Prime 191 := by norm_num
theorem s193 : Nat.Prime 193 := by norm_num
theorem s199 : Nat.Prime 199 := by norm_num
theorem s211 : Nat.Prime 211 := by norm_num
theorem s227 : Nat.Prime 227 := by norm_num
theorem s229 : Nat.Prime 229 := by norm_num
theorem s233 : Nat.Prime 233 := by norm_num
theorem s241 : Nat.Prime 241 := by norm_num
theorem s269 : Nat.Prime 269 := by norm_num
theorem s271 : Nat.Prime 271 := by norm_num
theorem s277 : Nat.Prime 277 := by norm_num
theorem s281 : Nat.Prime 281 := by norm_num
theorem s283 : Nat.Prime 283 := by norm_num
theorem s293 : Nat.Prime 293 := by norm_num
theorem s307 : Nat.Prime 307 := by norm_num
theorem s311 : Nat.Prime 311 := by norm_num
theorem s317 : Nat.Prime 317 := by norm_num
theorem s331 : Nat.Prime 331 := by norm_num
theorem s337 : Nat.Prime 337 := by norm_num
theorem s347 : Nat.Prime 347 := by norm_num
theorem s349 : Nat.Prime 349 := by norm_num
theorem s353 : Nat.Prime 353 := by norm_num
theorem s359 : Nat.Prime 359 := by norm_num
theorem s373 : Nat.Prime 373 := by norm_num
theorem s379 : Nat.Prime 379 := by norm_num
theorem s383 : Nat.Prime 383 := by norm_num
theorem s389 : Nat.Prime 389 := by norm_num
theorem s409 : Nat.Prime 409 := by norm_num
theorem s419 : Nat.Prime 419 := by norm_num
theorem s421 : Nat.Prime 421 := by norm_num
theorem s431 : Nat.Prime 431 := by norm_num
theorem s439 : Nat.Prime 439 := by norm_num
theorem s443 : Nat.Prime 443 := by norm_num
theorem s449 : Nat.Prime 449 := by norm_num
theorem s457 : Nat.Prime 457 := by norm_num
theorem s461 : Nat.Prime 461 := by norm_num
theorem s463 : Nat.Prime 463 := by norm_num
theorem s467 : Nat.Prime 467 := by norm_num
theorem s479 : Nat.Prime 479 := by norm_num
theorem s487 : Nat.Prime 487 := by norm_num
theorem s491 : Nat.Prime 491 := by norm_num
theorem s499 : Nat.Prime 499 := by norm_num
theorem s503 : Nat.Prime 503 := by norm_num
theorem s523 : Nat.Prime 523 := by norm_num
theorem s541 : Nat.Prime 541 := by norm_num
theorem s557 : Nat.Prime 557 := by norm_num
theorem s563 : Nat.Prime 563 := by norm_num
theorem s569 : Nat.Prime 569 := by norm_num
theorem s577 : Nat.Prime 577 := by norm_num
theorem s587 : Nat.Prime 587 := by norm_num
theorem s599 : Nat.Prime 599 := by norm_num
theorem s601 : Nat.Prime 601 := by norm_num
theorem s613 : Nat.Prime 613 := by norm_num
theorem s617 : Nat.Prime 617 := by norm_num
theorem s619 : Nat.Prime 619 := by norm_num
theorem s647 : Nat.Prime 647 := by norm_num
theorem s653 : Nat.Prime 653 := by norm_num
theorem s661 : Nat.Prime 661 := by norm_num
theorem s673 : Nat.Prime 673 := by norm_num
theorem s701 : Nat.Prime 701 := by norm_num
theorem s719 : Nat.Prime 719 := by norm_num
theorem s727 : Nat.Prime 727 := by norm_num
theorem s739 : Nat.Prime 739 := by norm_num
theorem s751 : Nat.Prime 751 := by norm_num
theorem s769 : Nat.Prime 769 := by norm_num
theorem s773 : Nat.Prime 773 := by norm_num
theorem s811 : Nat.Prime 811 := by norm_num
theorem s823 : Nat.Prime 823 := by norm_num
theorem s827 : Nat.Prime 827 := by norm_num
theorem s829 : Nat.Prime 829 := by norm_num
theorem s839 : Nat.Prime 839 := by norm_num
theorem s857 : Nat.Prime 857 := by norm_num
theorem s863 : Nat.Prime 863 := by norm_num
theorem s881 : Nat.Prime 881 := by norm_num
theorem s883 : Nat.Prime 883 := by norm_num
theorem s887 : Nat.Prime 887 := by norm_num
theorem s907 : Nat.Prime 907 := by norm_num
theorem s919 : Nat.Prime 919 := by norm_num
theorem s937 : Nat.Prime 937 := by norm_num
theorem s947 : Nat.Prime 947 := by norm_num
theorem s953 : Nat.Prime 953 := by norm_num
theorem s997 : Nat.Prime 997 := by norm_num
theorem s1009 : Nat.Prime 1009 := by norm_num
theorem s1013 : Nat.Prime 1013 := by norm_num
theorem s1019 : Nat.Prime 1019 := by norm_num
theorem s1031 : Nat.Prime 1031 := by norm_num
theorem s1033 : Nat.Prime 1033 := by norm_num
theorem s1049 : Nat.Prime 1049 := by norm_num
theorem s1051 : Nat.Prime 1051 := by norm_num
theorem s1061 : Nat.Prime 1061 := by norm_num
theorem s1063 : Nat.Prime 1063 := by norm_num
theorem s1069 : Nat.Prime 1069 := by norm_num
theorem s1087 : Nat.Prime 1087 := by norm_num
theorem s1117 : Nat.Prime 1117 := by norm_num
theorem s1123 : Nat.Prime 1123 := by norm_num
theorem s1129 : Nat.Prime 1129 := by norm_num
theorem s1153 : Nat.Prime 1153 := by norm_num
theorem s1163 : Nat.Prime 1163 := by norm_num
theorem s1187 : Nat.Prime 1187 := by norm_num
theorem s1201 : Nat.Prime 1201 := by norm_num
theorem s1213 : Nat.Prime 1213 := by norm_num
theorem s1217 : Nat.Prime 1217 := by norm_num
theorem s1229 : Nat.Prime 1229 := by norm_num
theorem s1231 : Nat.Prime 1231 := by norm_num
theorem s1259 : Nat.Prime 1259 := by norm_num
theorem s1291 : Nat.Prime 1291 := by norm_num
theorem s1297 : Nat.Prime 1297 := by norm_num
theorem s1301 : Nat.Prime 1301 := by norm_num
theorem s1303 : Nat.Prime 1303 := by norm_num
theorem s1327 : Nat.Prime 1327 := by norm_num
theorem s1373 : Nat.Prime 1373 := by norm_num
theorem s1381 : Nat.Prime 1381 := by norm_num
theorem s1409 : Nat.Prime 1409 := by norm_num
theorem s1429 : Nat.Prime 1429 := by norm_num
theorem s1433 : Nat.Prime 1433 := by norm_num
theorem s1451 : Nat.Prime 1451 := by norm_num
theorem s1453 : Nat.Prime 1453 := by norm_num
theorem s1459 : Nat.Prime 1459 := by norm_num
theorem s1471 : Nat.Prime 1471 := by norm_num
theorem s1489 : Nat.Prime 1489 := by norm_num
theorem s1531 : Nat.Prime 1531 := by norm_num
theorem s1543 : Nat.Prime 1543 := by norm_num
theorem s1549 : Nat.Prime 1549 := by norm_num
theorem s1567 : Nat.Prime 1567 := by norm_num
theorem s1579 : Nat.Prime 1579 := by norm_num
theorem s1597 : Nat.Prime 1597 := by norm_num
theorem s1601 : Nat.Prime 1601 := by norm_num
theorem s1607 : Nat.Prime 1607 := by norm_num
theorem s1619 : Nat.Prime 1619 := by norm_num
theorem s1637 : Nat.Prime 1637 := by norm_num
theorem s1663 : Nat.Prime 1663 := by norm_num
theorem s1669 : Nat.Prime 1669 := by norm_num
theorem s1693 : Nat.Prime 1693 := by norm_num
theorem s1697 : Nat.Prime 1697 := by norm_num
theorem s1709 : Nat.Prime 1709 := by norm_num
theorem s1721 : Nat.Prime 1721 := by norm_num
theorem s1723 : Nat.Prime 1723 := by norm_num
theorem s1741 : Nat.Prime 1741 := by norm_num
theorem s1747 : Nat.Prime 1747 := by norm_num
theorem s1753 : Nat.Prime 1753 := by norm_num
theorem s1759 : Nat.Prime 1759 := by norm_num
theorem s1777 : Nat.Prime 1777 := by norm_num
theorem s1783 : Nat.Prime 1783 := by norm_num
theorem s1801 : Nat.Prime 1801 := by norm_num
theorem s1811 : Nat.Prime 1811 := by norm_num
theorem s1831 : Nat.Prime 1831 := by norm_num
theorem s1847 : Nat.Prime 1847 := by norm_num
theorem s1861 : Nat.Prime 1861 := by norm_num
theorem s1867 : Nat.Prime 1867 := by norm_num
theorem s1873 : Nat.Prime 1873 := by norm_num
theorem s1877 : Nat.Prime 1877 := by norm_num
theorem s1879 : Nat.Prime 1879 := by norm_num
theorem s1901 : Nat.Prime 1901 := by norm_num
theorem s1907 : Nat.Prime 1907 := by norm_num
theorem s1913 : Nat.Prime 1913 := by norm_num
theorem s1933 : Nat.Prime 1933 := by norm_num
theorem s1951 : Nat.Prime 1951 := by norm_num
theorem s1973 : Nat.Prime 1973 := by norm_num
theorem s1979 : Nat.Prime 1979 := by norm_num
theorem s1993 : Nat.Prime 1993 := by norm_num
theorem s1997 : Nat.Prime 1997 := by norm_num
theorem s1999 : Nat.Prime 1999 := by norm_num
theorem s2003 : Nat.Prime 2003 := by norm_num
theorem s2039 : Nat.Prime 2039 := by norm_num
theorem s2053 : Nat.Prime 2053 := by norm_num
theorem s2081 : Nat.Prime 2081 := by norm_num
theorem s2083 : Nat.Prime 2083 := by norm_num
theorem s2087 : Nat.Prime 2087 := by norm_num
theorem s2089 : Nat.Prime 2089 := by norm_num
theorem s2099 : Nat.Prime 2099 := by norm_num
theorem s2111 : Nat.Prime 2111 := by norm_num
theorem s2113 : Nat.Prime 2113 := by norm_num
theorem s2131 : Nat.Prime 2131 := by norm_num
theorem s2137 : Nat.Prime 2137 := by norm_num
theorem s2143 : Nat.Prime 2143 := by norm_num
theorem s2161 : Nat.Prime 2161 := by norm_num
theorem s2179 : Nat.Prime 2179 := by norm_num
theorem s2207 : Nat.Prime 2207 := by norm_num
theorem s2213 : Nat.Prime 2213 := by norm_num
theorem s2239 : Nat.Prime 2239 := by norm_num
theorem s2251 : Nat.Prime 2251 := by norm_num
theorem s2281 : Nat.Prime 2281 := by norm_num
theorem s2287 : Nat.Prime 2287 := by norm_num
theorem s2293 : Nat.Prime 2293 := by norm_num
theorem s2297 : Nat.Prime 2297 := by norm_num
theorem s2309 : Nat.Prime 2309 := by norm_num
theorem s2311 : Nat.Prime 2311 := by norm_num
theorem s2347 : Nat.Prime 2347 := by norm_num
theorem s2371 : Nat.Prime 2371 := by norm_num
theorem s2377 : Nat.Prime 2377 := by norm_num
theorem s2411 : Nat.Prime 2411 := by norm_num
theorem s2417 : Nat.Prime 2417 := by norm_num
theorem s2423 : Nat.Prime 2423 := by norm_num
theorem s2447 : Nat.Prime 2447 := by norm_num
theorem s2459 : Nat.Prime 2459 := by norm_num
theorem s2467 : Nat.Prime 2467 := by norm_num
theorem s2473 : Nat.Prime 2473 := by norm_num
theorem s2521 : Nat.Prime 2521 := by norm_num
theorem s2539 : Nat.Prime 2539 := by norm_num
theorem s2551 : Nat.Prime 2551 := by norm_num
theorem s2557 : Nat.Prime 2557 := by norm_num
theorem s2579 : Nat.Prime 2579 := by norm_num
theorem s2591 : Nat.Prime 2591 := by norm_num
theorem s2593 : Nat.Prime 2593 := by norm_num
theorem s2617 : Nat.Prime 2617 := by norm_num
theorem s2621 : Nat.Prime 2621 := by norm_num
theorem s2633 : Nat.Prime 2633 := by norm_num
theorem s2657 : Nat.Prime 2657 := by norm_num
theorem s2659 : Nat.Prime 2659 := by norm_num
theorem s2663 : Nat.Prime 2663 := by norm_num
theorem s2671 : Nat.Prime 2671 := by norm_num
theorem s2677 : Nat.Prime 2677 := by norm_num
theorem s2683 : Nat.Prime 2683 := by norm_num
theorem s2699 : Nat.Prime 2699 := by norm_num
theorem s2713 : Nat.Prime 2713 := by norm_num
theorem s2719 : Nat.Prime 2719 := by norm_num
theorem s2729 : Nat.Prime 2729 := by norm_num
theorem s2731 : Nat.Prime 2731 := by norm_num
theorem s2749 : Nat.Prime 2749 := by norm_num
theorem s2777 : Nat.Prime 2777 := by norm_num
theorem s2789 : Nat.Prime 2789 := by norm_num
theorem s2797 : Nat.Prime 2797 := by norm_num
theorem s2801 : Nat.Prime 2801 := by norm_num
theorem s2803 : Nat.Prime 2803 := by norm_num
theorem s2833 : Nat.Prime 2833 := by norm_num
theorem s2843 : Nat.Prime 2843 := by norm_num
theorem s2857 : Nat.Prime 2857 := by norm_num
theorem s2861 : Nat.Prime 2861 := by norm_num
theorem s2887 : Nat.Prime 2887 := by norm_num
theorem s2897 : Nat.Prime 2897 := by norm_num
theorem s2903 : Nat.Prime 2903 := by norm_num
theorem s2917 : Nat.Prime 2917 := by norm_num
theorem s2963 : Nat.Prime 2963 := by norm_num
theorem s2969 : Nat.Prime 2969 := by norm_num
theorem s2971 : Nat.Prime 2971 := by norm_num
theorem s2999 : Nat.Prime 2999 := by norm_num
theorem s3001 : Nat.Prime 3001 := by norm_num
theorem s3011 : Nat.Prime 3011 := by norm_num
theorem s3019 : Nat.Prime 3019 := by norm_num
theorem s3023 : Nat.Prime 3023 := by norm_num
theorem s3041 : Nat.Prime 3041 := by norm_num
theorem s3049 : Nat.Prime 3049 := by norm_num
theorem s3079 : Nat.Prime 3079 := by norm_num
theorem s3083 : Nat.Prime 3083 := by norm_num
theorem s3109 : Nat.Prime 3109 := by norm_num
theorem s3119 : Nat.Prime 3119 := by norm_num
theorem s3169 : Nat.Prime 3169 := by norm_num
theorem s3181 : Nat.Prime 3181 := by norm_num
theorem s3187 : Nat.Prime 3187 := by norm_num
theorem s3191 : Nat.Prime 3191 := by norm_num
theorem s3217 : Nat.Prime 3217 := by norm_num
theorem s3229 : Nat.Prime 3229 := by norm_num
theorem s3257 : Nat.Prime 3257 := by norm_num
theorem s3259 : Nat.Prime 3259 := by norm_num
theorem s3271 : Nat.Prime 3271 := by norm_num
theorem s3299 : Nat.Prime 3299 := by norm_num
theorem s3301 : Nat.Prime 3301 := by norm_num
theorem s3313 : Nat.Prime 3313 := by norm_num
theorem s3319 : Nat.Prime 3319 := by norm_num
theorem s3343 : Nat.Prime 3343 := by norm_num
theorem s3359 : Nat.Prime 3359 := by norm_num
theorem s3361 : Nat.Prime 3361 := by norm_num
theorem s3373 : Nat.Prime 3373 := by norm_num
theorem s3389 : Nat.Prime 3389 := by norm_num
theorem s3391 : Nat.Prime 3391 := by norm_num
theorem s3461 : Nat.Prime 3461 := by norm_num
theorem s3463 : Nat.Prime 3463 := by norm_num
theorem s3467 : Nat.Prime 3467 := by norm_num
theorem s3469 : Nat.Prime 3469 := by norm_num
theorem s3499 : Nat.Prime 3499 := by norm_num
theorem s3517 : Nat.Prime 3517 := by norm_num
theorem s3527 : Nat.Prime 3527 := by norm_num
theorem s3529 : Nat.Prime 3529 := by norm_num
theorem s3539 : Nat.Prime 3539 := by norm_num
theorem s3541 : Nat.Prime 3541 := by norm_num
theorem s3557 : Nat.Prime 3557 := by norm_num
theorem s3559 : Nat.Prime 3559 := by norm_num
theorem s3571 : Nat.Prime 3571 := by norm_num
theorem s3607 : Nat.Prime 3607 := by norm_num
theorem s3613 : Nat.Prime 3613 := by norm_num
theorem s3617 : Nat.Prime 3617 := by norm_num
theorem s3637 : Nat.Prime 3637 := by norm_num
theorem s3643 : Nat.Prime 3643 := by norm_num
theorem s3659 : Nat.Prime 3659 := by norm_num
theorem s3677 : Nat.Prime 3677 := by norm_num
theorem s3697 : Nat.Prime 3697 := by norm_num
theorem s3701 : Nat.Prime 3701 := by norm_num
theorem s3709 : Nat.Prime 3709 := by norm_num
theorem s3719 : Nat.Prime 3719 := by norm_num
theorem s3733 : Nat.Prime 3733 := by norm_num
theorem s3739 : Nat.Prime 3739 := by norm_num
theorem s3767 : Nat.Prime 3767 := by norm_num
theorem s3779 : Nat.Prime 3779 := by norm_num
theorem s3793 : Nat.Prime 3793 := by norm_num
theorem s3853 : Nat.Prime 3853 := by norm_num
theorem s3863 : Nat.Prime 3863 := by norm_num
theorem s3917 : Nat.Prime 3917 := by norm_num
theorem s3919 : Nat.Prime 3919 := by norm_num
theorem s3929 : Nat.Prime 3929 := by norm_num
theorem s4027 : Nat.Prime 4027 := by norm_num
theorem s4157 : Nat.Prime 4157 := by norm_num
theorem s4201 : Nat.Prime 4201 := by norm_num
theorem s4243 : Nat.Prime 4243 := by norm_num
theorem s4373 : Nat.Prime 4373 := by norm_num
theorem s4423 : Nat.Prime 4423 := by norm_num
theorem s4637 : Nat.Prime 4637 := by norm_num
theorem s4721 : Nat.Prime 4721 := by norm_num
theorem s4877 : Nat.Prime 4877 := by norm_num
theorem s4951 : Nat.Prime 4951 := by norm_num
theorem s5167 : Nat.Prime 5167 := by norm_num
theorem s5179 : Nat.Prime 5179 := by norm_num
theorem s5197 : Nat.Prime 5197 := by norm_num
theorem s5333 : Nat.Prime 5333 := by norm_num
theorem s5441 : Nat.Prime 5441 := by norm_num
theorem s5483 : Nat.Prime 5483 := by norm_num
theorem s5821 : Nat.Prime 5821 := by norm_num
theorem s5843 : Nat.Prime 5843 := by norm_num
theorem s6151 : Nat.Prime 6151 := by norm_num
theorem s6379 : Nat.Prime 6379 := by norm_num
theorem s6427 : Nat.Prime 6427 := by norm_num
theorem s6449 : Nat.Prime 6449 := by norm_num
theorem s6491 : Nat.Prime 6491 := by norm_num
theorem s6547 : Nat.Prime 6547 := by norm_num
theorem s6577 : Nat.Prime 6577 := by norm_num
theorem s6599 : Nat.Prime 6599 := by norm_num
theorem s6619 : Nat.Prime 6619 := by norm_num
theorem s6971 : Nat.Prime 6971 := by norm_num
theorem s7159 : Nat.Prime 7159 := by norm_num
theorem s7333 : Nat.Prime 7333 := by norm_num
theorem s7369 : Nat.Prime 7369 := by norm_num
theorem s7507 : Nat.Prime 7507 := by norm_num
theorem s7541 : Nat.Prime 7541 := by norm_num
theorem s7687 : Nat.Prime 7687 := by norm_num
theorem s7963 : Nat.Prime 7963 := by norm_num
theorem s8009 : Nat.Prime 8009 := by norm_num
theorem s8269 : Nat.Prime 8269 := by norm_num
theorem s8389 : Nat.Prime 8389 := by norm_num
theorem s8501 : Nat.Prime 8501 := by norm_num
theorem s8599 : Nat.Prime 8599 := by norm_num
theorem s8609 : Nat.Prime 8609 := by norm_num
theorem s8821 : Nat.Prime 8821 := by norm_num
theorem s8999 : Nat.Prime 8999 := by norm_num
theorem s9001 : Nat.Prime 9001 := by norm_num
theorem s9319 : Nat.Prime 9319 := by norm_num
theorem s9643 : Nat.Prime 9643 := by norm_num
theorem s9781 : Nat.Prime 9781 := by norm_num
theorem s10159 : Nat.Prime 10159 := by norm_num
theorem s10391 : Nat.Prime 10391 := by norm_num
theorem s10631 : Nat.Prime 10631 := by norm_num
theorem s10639 : Nat.Prime 10639 := by norm_num
theorem s10723 : Nat.Prime 10723 := by norm_num
theorem s10729 : Nat.Prime 10729 := by norm_num
theorem s10781 : Nat.Prime 10781 := by norm_num
theorem s10853 : Nat.Prime 10853 := by norm_num
theorem s10867 : Nat.Prime 10867 := by norm_num
theorem s10987 : Nat.Prime 10987 := by norm_num
theorem s11083 : Nat.Prime 11083 := by norm_num
theorem s11119 : Nat.Prime 11119 := by norm_num
theorem s11467 : Nat.Prime 11467 := by norm_num
theorem s11489 : Nat.Prime 11489 := by norm_num
theorem s11587 : Nat.Prime 11587 := by norm_num
theorem s11779 : Nat.Prime 11779 := by norm_num
theorem s11863 : Nat.Prime 11863 := by norm_num
theorem s12043 : Nat.Prime 12043 := by norm_num
theorem s12251 : Nat.Prime 12251 := by norm_num
theorem s12379 : Nat.Prime 12379 := by norm_num
theorem s12763 : Nat.Prime 12763 := by norm_num
theorem s13103 : Nat.Prime 13103 := by norm_num
theorem s13313 : Nat.Prime 13313 := by norm_num
theorem s13367 : Nat.Prime 13367 := by norm_num
theorem s13477 : Nat.Prime 13477 := by norm_num
theorem s13807 : Nat.Prime 13807 := by norm_num
theorem s14107 : Nat.Prime 14107 := by norm_num
theorem s14153 : Nat.Prime 14153 := by norm_num
theorem s14449 : Nat.Prime 14449 := by norm_num
theorem s14713 : Nat.Prime 14713 := by norm_num
theorem s14923 : Nat.Prime 14923 := by norm_num
theorem s15083 : Nat.Prime 15083 := by norm_num
theorem s15307 : Nat.Prime 15307 := by norm_num
theorem s15451 : Nat.Prime 15451 := by norm_num
theorem s15667 : Nat.Prime 15667 := by norm_num
theorem s16091 : Nat.Prime 16091 := by norm_num
theorem s16223 : Nat.Prime 16223 := by norm_num
theorem s16603 : Nat.Prime 16603 := by norm_num
theorem s16979 : Nat.Prime 16979 := by norm_num
theorem s16981 : Nat.Prime 16981 := by norm_num
theorem s17497 : Nat.Prime 17497 := by norm_num
theorem s17659 : Nat.Prime 17659 := by norm_num
theorem s18049 : Nat.Prime 18049 := by norm_num
theorem s18211 : Nat.Prime 18211 := by norm_num
theorem s18637 : Nat.Prime 18637 := by norm_num
theorem s18869 : Nat.Prime 18869 := by norm_num
theorem s18979 : Nat.Prime 18979 := by norm_num
theorem s19463 : Nat.Prime 19463 := by norm_num
theorem s19469 : Nat.Prime 19469 := by norm_num
theorem s19507 : Nat.Prime 19507 := by norm_num
theorem s19541 : Nat.Prime 19541 := by norm_num
theorem s20231 : Nat.Prime 20231 := by norm_num
theorem s20333 : Nat.Prime 20333 := by norm_num
theorem s20443 : Nat.Prime 20443 := by norm_num
theorem s20681 : Nat.Prime 20681 := by norm_num
theorem s20809 : Nat.Prime 20809 := by norm_num
theorem s21163 : Nat.Prime 21163 := by norm_num
theorem s21397 : Nat.Prime 21397 := by norm_num
theorem s21739 : Nat.Prime 21739 := by norm_num
theorem s21841 : Nat.Prime 21841 := by norm_num
theorem s23417 : Nat.Prime 23417 := by norm_num
theorem s23813 : Nat.Prime 23813 := by norm_num
theorem s23917 : Nat.Prime 23917 := by norm_num
theorem s24223 : Nat.Prime 24223 := by norm_num
theorem s24281 : Nat.Prime 24281 := by norm_num
theorem s24469 : Nat.Prime 24469 := by norm_num
theorem s24571 : Nat.Prime 24571 := by norm_num
theorem s24671 : Nat.Prime 24671 := by norm_num
theorem s24851 : Nat.Prime 24851 := by norm_num
theorem s25073 : Nat.Prime 25073 := by norm_num
theorem s26339 : Nat.Prime 26339 := by norm_num
theorem s26417 : Nat.Prime 26417 := by norm_num
theorem s26449 : Nat.Prime 26449 := by norm_num
theorem s26953 : Nat.Prime 26953 := by norm_num
theorem s27883 : Nat.Prime 27883 := by norm_num
theorem s28657 : Nat.Prime 28657 := by norm_num
theorem s28879 : Nat.Prime 28879 := by norm_num
theorem s29537 : Nat.Prime 29537 := by norm_num
theorem s29573 : Nat.Prime 29573 := by norm_num
theorem s31277 : Nat.Prime 31277 := by norm_num
theorem s33569 : Nat.Prime 33569 := by norm_num
theorem s33739 : Nat.Prime 33739 := by norm_num
theorem s35279 : Nat.Prime 35279 := by norm_num
theorem s36277 : Nat.Prime 36277 := by norm_num
theorem s37273 : Nat.Prime 37273 := by norm_num
theorem s37993 : Nat.Prime 37993 := by norm_num
theorem s39769 : Nat.Prime 39769 := by norm_num
theorem s40361 : Nat.Prime 40361 := by norm_num
theorem s40697 : Nat.Prime 40697 := by norm_num
theorem s41161 : Nat.Prime 41161 := by norm_num
theorem s41611 : Nat.Prime 41611 := by norm_num
theorem s41801 : Nat.Prime 41801 := by norm_num
theorem s42239 : Nat.Prime 42239 := by norm_num
theorem s42787 : Nat.Prime 42787 := by norm_num
theorem s42793 : Nat.Prime 42793 := by norm_num
theorem s43003 : Nat.Prime 43003 := by norm_num
theorem s43411 : Nat.Prime 43411 := by norm_num
theorem s43867 : Nat.Prime 43867 := by norm_num
theorem s44389 : Nat.Prime 44389 := by norm_num
theorem s44563 : Nat.Prime 44563 := by norm_num
theorem s44879 : Nat.Prime 44879 := by norm_num
theorem s45343 : Nat.Prime 45343 := by norm_num
theorem s47507 : Nat.Prime 47507 := by norm_num
theorem s47681 : Nat.Prime 47681 := by norm_num
theorem s47741 : Nat.Prime 47741 := by norm_num
theorem s49747 : Nat.Prime 49747 := by norm_num
theorem s50651 : Nat.Prime 50651 := by norm_num
theorem s52363 : Nat.Prime 52363 := by norm_num
theorem s52709 : Nat.Prime 52709 := by norm_num
theorem s54409 : Nat.Prime 54409 := by norm_num
theorem s56473 : Nat.Prime 56473 := by norm_num
theorem s56531 : Nat.Prime 56531 := by norm_num
theorem s57383 : Nat.Prime 57383 := by norm_num
theorem s57829 : Nat.Prime 57829 := by norm_num
theorem s60331 : Nat.Prime 60331 := by norm_num
theorem s61673 : Nat.Prime 61673 := by norm_num
theorem s64489 : Nat.Prime 64489 := by norm_num
theorem s65761 : Nat.Prime 65761 := by norm_num
theorem s66457 : Nat.Prime 66457 := by norm_num
theorem s68071 : Nat.Prime 68071 := by norm_num
theorem s69847 : Nat.Prime 69847 := by norm_num
theorem s71549 : Nat.Prime 71549 := by norm_num
theorem s73277 : Nat.Prime 73277 := by norm_num
theorem s75659 : Nat.Prime 75659 := by norm_num
theorem s75931 : Nat.Prime 75931 := by norm_num
theorem s77239 : Nat.Prime 77239 := by norm_num
theorem s78163 : Nat.Prime 78163 := by norm_num
theorem s80429 : Nat.Prime 80429 := by norm_num
theorem s80761 : Nat.Prime 80761 := by norm_num
theorem s80831 : Nat.Prime 80831 := by norm_num
theorem s81671 : Nat.Prime 81671 := by norm_num
theorem s82393 : Nat.Prime 82393 := by norm_num
theorem s83221 : Nat.Prime 83221 := by norm_num
theorem s84509 : Nat.Prime 84509 := by norm_num
theorem s86371 : Nat.Prime 86371 := by norm_num
theorem s87187 : Nat.Prime 87187 := by norm_num
theorem s87751 : Nat.Prime 87751 := by norm_num
theorem s95603 : Nat.Prime 95603 := by norm_num
theorem s96787 : Nat.Prime 96787 := by norm_num

def pr_2422099 : Nat.Prime 2422099 :=
  lucas_w 2422099 3 2 2 [2, 3, 7, 47, 409] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s47 (pc s409 pn)))))

def pr_2109553 : Nat.Prime 2109553 :=
  lucas_w 2109553 11 2 4 [2, 3, 71, 619] (by decide +kernel) (pc s2 (pc s3 (pc s71 (pc s619 pn))))

def pr_214507 : Nat.Prime 214507 :=
  lucas_w 214507 3 2 2 [2, 3, 17, 701] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s701 pn))))

def pr_124153 : Nat.Prime 124153 :=
  lucas_w 124153 30 2 3 [2, 3, 7, 739] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s739 pn))))

def pr_1145597046576907 : Nat.Prime 1145597046576907 :=
  lucas_w 1145597046576907 3 4 2 [2, 3, 7, 11, 811, 3701, 10729] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s11 (pc s811 (pc s3701 (pc s10729 pn)))))))

def pr_9634369 : Nat.Prime 9634369 :=
  lucas_w 9634369 7 2 6 [2, 3, 19, 139] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s139 pn))))

def pr_1025887 : Nat.Prime 1025887 :=
  lucas_w 1025887 3 2 1 [2, 3, 19, 8999] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s8999 pn))))

def pr_1729645483 : Nat.Prime 1729645483 :=
  lucas_w 1729645483 3 2 1 [2, 3, 281, 1025887] (by decide +kernel) (pc s2 (pc s3 (pc s281 (pc pr_1025887 pn))))

def pr_1349985199 : Nat.Prime 1349985199 :=
  lucas_w 1349985199 3 2 1 [2, 3, 17, 2039, 6491] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s2039 (pc s6491 pn)))))

def pr_1255486235071 : Nat.Prime 1255486235071 :=
  lucas_w 1255486235071 3 3 1 [2, 3, 5, 31, 1349985199] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s31 (pc pr_1349985199 pn)))))

def pr_87884036454971 : Nat.Prime 87884036454971 :=
  lucas_w 87884036454971 6 3 1 [2, 5, 7, 1255486235071] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc pr_1255486235071 pn))))

def pr_874226839 : Nat.Prime 874226839 :=
  lucas_w 874226839 13 2 1 [2, 3, 53, 947, 2903] (by decide +kernel) (pc s2 (pc s3 (pc s53 (pc s947 (pc s2903 pn)))))

def pr_181452774249163 : Nat.Prime 181452774249163 :=
  lucas_w 181452774249163 2 3 2 [2, 3, 13, 887, 874226839] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s887 (pc pr_874226839 pn)))))

def pr_31893604453938128429567878547 : Nat.Prime 31893604453938128429567878547 :=
  lucas_w 31893604453938128429567878547 2 6 1 [2, 87884036454971, 181452774249163] (by decide +kernel) (pc s2 (pc pr_87884036454971 (pc pr_181452774249163 pn)))

def pr_69787377067722881486602094502761253930262932578924438539 : Nat.Prime 69787377067722881486602094502761253930262932578924438539 :=
  lucas_w 69787377067722881486602094502761253930262932578924438539 11 12 2 [2, 3, 7, 11, 157, 199, 827, 9634369, 1729645483, 31893604453938128429567878547] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s11 (pc s157 (pc s199 (pc s827 (pc pr_9634369 (pc pr_1729645483 (pc pr_31893604453938128429567878547 pn))))))))))

def pr_56988439 : Nat.Prime 56988439 :=
  lucas_w 56988439 3 2 1 [2, 3, 13, 137, 5333] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s137 (pc s5333 pn)))))

def pr_790250473 : Nat.Prime 790250473 :=
  lucas_w 790250473 5 2 3 [2, 3, 11, 349, 953] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s349 (pc s953 pn)))))

def pr_901097 : Nat.Prime 901097 :=
  lucas_w 901097 5 2 3 [2, 7, 16091] (by decide +kernel) (pc s2 (pc s7 (pc s16091 pn)))

def pr_3085211952481 : Nat.Prime 3085211952481 :=
  lucas_w 3085211952481 22 3 5 [2, 3, 5, 7, 1019, 901097] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s1019 (pc pr_901097 pn))))))

def pr_773251 : Nat.Prime 773251 :=
  lucas_w 773251 13 2 3 [2, 3, 5, 1031] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1031 pn))))

def pr_11429309 : Nat.Prime 11429309 :=
  lucas_w 11429309 2 2 2 [2, 11, 421, 617] (by decide +kernel) (pc s2 (pc s11 (pc s421 (pc s617 pn))))

def pr_24651922299337 : Nat.Prime 24651922299337 :=
  lucas_w 24651922299337 15 3 3 [2, 3, 29, 1033, 11429309] (by decide +kernel) (pc s2 (pc s3 (pc s29 (pc s1033 (pc pr_11429309 pn)))))

def pr_586153 : Nat.Prime 586153 :=
  lucas_w 586153 5 2 3 [2, 3, 7, 1163] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s1163 pn))))

def pr_26015176530521 : Nat.Prime 26015176530521 :=
  lucas_w 26015176530521 3 3 3 [2, 5, 31, 73, 1051, 8821] (by decide +kernel) (pc s2 (pc s5 (pc s31 (pc s73 (pc s1051 (pc s8821 pn))))))

def pr_2067568579 : Nat.Prime 2067568579 :=
  lucas_w 2067568579 10 2 4 [2, 3, 23, 523, 1061] (by decide +kernel) (pc s2 (pc s3 (pc s23 (pc s523 (pc s1061 pn)))))

def pr_64826299 : Nat.Prime 64826299 :=
  lucas_w 64826299 3 2 3 [2, 3, 1069, 1123] (by decide +kernel) (pc s2 (pc s3 (pc s1069 (pc s1123 pn))))

def pr_11984592409 : Nat.Prime 11984592409 :=
  lucas_w 11984592409 7 3 3 [2, 3, 17, 61, 443, 1087] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s61 (pc s443 (pc s1087 pn))))))

def pr_191918473 : Nat.Prime 191918473 :=
  lucas_w 191918473 5 2 3 [2, 3, 1117, 7159] (by decide +kernel) (pc s2 (pc s3 (pc s1117 (pc s7159 pn))))

def pr_5297035427 : Nat.Prime 5297035427 :=
  lucas_w 5297035427 5 3 1 [2, 29, 41, 1129, 1973] (by decide +kernel) (pc s2 (pc s29 (pc s41 (pc s1129 (pc s1973 pn)))))

def pr_115262449 : Nat.Prime 115262449 :=
  lucas_w 115262449 19 2 4 [2, 3, 7, 17, 1187] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 (pc s1187 pn)))))

def pr_2983620281 : Nat.Prime 2983620281 :=
  lucas_w 2983620281 3 2 3 [2, 5, 173, 359, 1201] (by decide +kernel) (pc s2 (pc s5 (pc s173 (pc s359 (pc s1201 pn)))))

def pr_1014889 : Nat.Prime 1014889 :=
  lucas_w 1014889 11 2 3 [2, 3, 7, 863] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s863 pn))))

def pr_4039781 : Nat.Prime 4039781 :=
  lucas_w 4039781 2 2 2 [2, 5, 19, 10631] (by decide +kernel) (pc s2 (pc s5 (pc s19 (pc s10631 pn))))

def pr_3777892251034479160417 : Nat.Prime 3777892251034479160417 :=
  lucas_w 3777892251034479160417 5 5 5 [2, 3, 41, 193, 1213, 1014889, 4039781] (by decide +kernel) (pc s2 (pc s3 (pc s41 (pc s193 (pc s1213 (pc pr_1014889 (pc pr_4039781 pn)))))))

def pr_407042689 : Nat.Prime 407042689 :=
  lucas_w 407042689 17 2 7 [2, 3, 13, 67, 1217] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s67 (pc s1217 pn)))))

def pr_19649950753 : Nat.Prime 19649950753 :=
  lucas_w 19649950753 7 3 5 [2, 3, 17, 1231, 9781] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s1231 (pc s9781 pn)))))

def pr_8939923 : Nat.Prime 8939923 :=
  lucas_w 8939923 5 2 1 [2, 3, 409, 3643] (by decide +kernel) (pc s2 (pc s3 (pc s409 (pc s3643 pn))))

def pr_1928747713 : Nat.Prime 1928747713 :=
  lucas_w 1928747713 10 2 6 [2, 3, 79, 101, 1259] (by decide +kernel) (pc s2 (pc s3 (pc s79 (pc s101 (pc s1259 pn)))))

def pr_392477 : Nat.Prime 392477 :=
  lucas_w 392477 3 2 2 [2, 7, 107, 131] (by decide +kernel) (pc s2 (pc s7 (pc s107 (pc s131 pn))))

def pr_5784326027 : Nat.Prime 5784326027 :=
  lucas_w 5784326027 2 3 1 [2, 7369, 392477] (by decide +kernel) (pc s2 (pc s7369 (pc pr_392477 pn)))

def pr_16981242584548819 : Nat.Prime 16981242584548819 :=
  lucas_w 16981242584548819 3 4 1 [2, 3, 379, 1291, 5784326027] (by decide +kernel) (pc s2 (pc s3 (pc s379 (pc s1291 (pc pr_5784326027 pn)))))

def pr_24982127 : Nat.Prime 24982127 :=
  lucas_w 24982127 5 2 1 [2, 13, 487, 1973] (by decide +kernel) (pc s2 (pc s13 (pc s487 (pc s1973 pn))))

def pr_2047008409 : Nat.Prime 2047008409 :=
  lucas_w 2047008409 7 2 3 [2, 3, 1297, 65761] (by decide +kernel) (pc s2 (pc s3 (pc s1297 (pc s65761 pn))))

def pr_35970049 : Nat.Prime 35970049 :=
  lucas_w 35970049 13 2 10 [2, 3, 1301] (by decide +kernel) (pc s2 (pc s3 (pc s1301 pn)))

def pr_111304867 : Nat.Prime 111304867 :=
  lucas_w 111304867 3 2 1 [2, 3, 23, 619, 1303] (by decide +kernel) (pc s2 (pc s3 (pc s23 (pc s619 (pc s1303 pn)))))

def pr_145687 : Nat.Prime 145687 :=
  lucas_w 145687 3 2 1 [2, 3, 24281] (by decide +kernel) (pc s2 (pc s3 (pc s24281 pn)))

def pr_150209 : Nat.Prime 150209 :=
  lucas_w 150209 3 2 6 [2, 2347] (by decide +kernel) (pc s2 (pc s2347 pn))

def pr_810098767097 : Nat.Prime 810098767097 :=
  lucas_w 810098767097 3 3 3 [2, 491, 1373, 150209] (by decide +kernel) (pc s2 (pc s491 (pc s1373 (pc pr_150209 pn))))

def pr_20816599 : Nat.Prime 20816599 :=
  lucas_w 20816599 11 2 2 [2, 3, 11, 53, 541] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s53 (pc s541 pn)))))

def pr_1956760307 : Nat.Prime 1956760307 :=
  lucas_w 1956760307 2 2 1 [2, 47, 20816599] (by decide +kernel) (pc s2 (pc s47 (pc pr_20816599 pn)))

def pr_362363 : Nat.Prime 362363 :=
  lucas_w 362363 2 2 1 [2, 7, 11, 13, 181] (by decide +kernel) (pc s2 (pc s7 (pc s11 (pc s13 (pc s181 pn)))))

def pr_18118151 : Nat.Prime 18118151 :=
  lucas_w 18118151 7 2 2 [2, 5, 362363] (by decide +kernel) (pc s2 (pc s5 (pc pr_362363 pn)))

def pr_1126897 : Nat.Prime 1126897 :=
  lucas_w 1126897 5 2 4 [2, 3, 17, 1381] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s1381 pn))))

def pr_563449 : Nat.Prime 563449 :=
  lucas_w 563449 7 2 3 [2, 3, 17, 1381] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s1381 pn))))

def pr_73453241 : Nat.Prime 73453241 :=
  lucas_w 73453241 3 2 3 [2, 5, 7, 19, 13807] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc s19 (pc s13807 pn)))))

def pr_86936317917961 : Nat.Prime 86936317917961 :=
  lucas_w 86936317917961 19 3 3 [2, 3, 5, 7, 1409, 73453241] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s1409 (pc pr_73453241 pn))))))

def pr_171481 : Nat.Prime 171481 :=
  lucas_w 171481 11 2 3 [2, 3, 5, 1429] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1429 pn))))

def pr_53986843 : Nat.Prime 53986843 :=
  lucas_w 53986843 37 2 2 [2, 3, 7, 13, 23, 1433] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s13 (pc s23 (pc s1433 pn))))))

def pr_52447489 : Nat.Prime 52447489 :=
  lucas_w 52447489 7 2 8 [2, 3, 47, 1453] (by decide +kernel) (pc s2 (pc s3 (pc s47 (pc s1453 pn))))

def pr_758274589 : Nat.Prime 758274589 :=
  lucas_w 758274589 2 2 3 [2, 3, 389, 18049] (by decide +kernel) (pc s2 (pc s3 (pc s389 (pc s18049 pn))))

def pr_53103486016849 : Nat.Prime 53103486016849 :=
  lucas_w 53103486016849 17 3 4 [2, 3, 1459, 758274589] (by decide +kernel) (pc s2 (pc s3 (pc s1459 (pc pr_758274589 pn))))

def pr_12603529 : Nat.Prime 12603529 :=
  lucas_w 12603529 41 2 3 [2, 3, 7, 17, 1471] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 (pc s1471 pn)))))

def pr_178681 : Nat.Prime 178681 :=
  lucas_w 178681 7 2 3 [2, 3, 5, 1489] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1489 pn))))

def pr_24260227 : Nat.Prime 24260227 :=
  lucas_w 24260227 3 2 1 [2, 3, 19, 139, 1531] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s139 (pc s1531 pn)))))

def pr_159169 : Nat.Prime 159169 :=
  lucas_w 159169 7 2 6 [2, 3, 829] (by decide +kernel) (pc s2 (pc s3 (pc s829 pn)))

def pr_17190253 : Nat.Prime 17190253 :=
  lucas_w 17190253 6 2 3 [2, 3, 159169] (by decide +kernel) (pc s2 (pc s3 (pc pr_159169 pn)))

def pr_330259140637 : Nat.Prime 330259140637 :=
  lucas_w 330259140637 5 3 2 [2, 3, 1601, 17190253] (by decide +kernel) (pc s2 (pc s3 (pc s1601 (pc pr_17190253 pn))))

def pr_48540167454263713 : Nat.Prime 48540167454263713 :=
  lucas_w 48540167454263713 5 4 5 [2, 3, 1531, 330259140637] (by decide +kernel) (pc s2 (pc s3 (pc s1531 (pc pr_330259140637 pn))))

def pr_45512329 : Nat.Prime 45512329 :=
  lucas_w 45512329 13 2 3 [2, 3, 1229, 1543] (by decide +kernel) (pc s2 (pc s3 (pc s1229 (pc s1543 pn))))

def pr_4551233 : Nat.Prime 4551233 :=
  lucas_w 4551233 3 2 6 [2, 7, 10159] (by decide +kernel) (pc s2 (pc s7 (pc s10159 pn)))

def pr_268297 : Nat.Prime 268297 :=
  lucas_w 268297 5 2 3 [2, 3, 7, 1597] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s1597 pn))))

def pr_3957673 : Nat.Prime 3957673 :=
  lucas_w 3957673 5 2 3 [2, 3, 103, 1601] (by decide +kernel) (pc s2 (pc s3 (pc s103 (pc s1601 pn))))

def pr_1409134715929 : Nat.Prime 1409134715929 :=
  lucas_w 1409134715929 7 3 7 [2, 3, 1619, 49747] (by decide +kernel) (pc s2 (pc s3 (pc s1619 (pc s49747 pn))))

def pr_7343741 : Nat.Prime 7343741 :=
  lucas_w 7343741 2 2 2 [2, 5, 599, 613] (by decide +kernel) (pc s2 (pc s5 (pc s599 (pc s613 pn))))

def pr_49666564149465937 : Nat.Prime 49666564149465937 :=
  lucas_w 49666564149465937 5 4 4 [2, 3, 17, 61, 83, 1637, 7343741] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s61 (pc s83 (pc s1637 (pc pr_7343741 pn)))))))

def pr_4705669 : Nat.Prime 4705669 :=
  lucas_w 4705669 2 2 3 [2, 3, 11, 17, 233] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s17 (pc s233 pn)))))

def pr_43863289 : Nat.Prime 43863289 :=
  lucas_w 43863289 11 2 3 [2, 3, 7, 157, 1663] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s157 (pc s1663 pn)))))

def pr_10728138067 : Nat.Prime 10728138067 :=
  lucas_w 10728138067 3 3 1 [2, 3, 457, 1693, 2311] (by decide +kernel) (pc s2 (pc s3 (pc s457 (pc s1693 (pc s2311 pn)))))

def pr_2682034517 : Nat.Prime 2682034517 :=
  lucas_w 2682034517 2 2 2 [2, 7, 41, 79, 29573] (by decide +kernel) (pc s2 (pc s7 (pc s41 (pc s79 (pc s29573 pn)))))

def pr_2960303 : Nat.Prime 2960303 :=
  lucas_w 2960303 5 2 1 [2, 179, 8269] (by decide +kernel) (pc s2 (pc s179 (pc s8269 pn)))

def pr_4999363 : Nat.Prime 4999363 :=
  lucas_w 4999363 3 2 1 [2, 3, 491, 1697] (by decide +kernel) (pc s2 (pc s3 (pc s491 (pc s1697 pn))))

def pr_1249841 : Nat.Prime 1249841 :=
  lucas_w 1249841 6 2 4 [2, 5, 17, 919] (by decide +kernel) (pc s2 (pc s5 (pc s17 (pc s919 pn))))

def pr_165449 : Nat.Prime 165449 :=
  lucas_w 165449 3 2 3 [2, 20681] (by decide +kernel) (pc s2 (pc s20681 pn))

def pr_330899 : Nat.Prime 330899 :=
  lucas_w 330899 2 2 1 [2, 165449] (by decide +kernel) (pc s2 (pc pr_165449 pn))

def pr_25810123 : Nat.Prime 25810123 :=
  lucas_w 25810123 2 2 1 [2, 3, 13, 330899] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc pr_330899 pn))))

def pr_3561023 : Nat.Prime 3561023 :=
  lucas_w 3561023 5 2 1 [2, 269, 6619] (by decide +kernel) (pc s2 (pc s269 (pc s6619 pn)))

def pr_812097313 : Nat.Prime 812097313 :=
  lucas_w 812097313 7 2 5 [2, 3, 13, 37, 43, 409] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s37 (pc s43 (pc s409 pn))))))

def pr_4320357705161 : Nat.Prime 4320357705161 :=
  lucas_w 4320357705161 6 3 3 [2, 5, 7, 19, 812097313] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc s19 (pc pr_812097313 pn)))))

def pr_92309358937833238219 : Nat.Prime 92309358937833238219 :=
  lucas_w 92309358937833238219 2 5 1 [2, 3, 3561023, 4320357705161] (by decide +kernel) (pc s2 (pc s3 (pc pr_3561023 (pc pr_4320357705161 pn))))

def pr_7206943846302214762793855636059411 : Nat.Prime 7206943846302214762793855636059411 :=
  lucas_w 7206943846302214762793855636059411 3 8 1 [2, 3, 5, 59, 1709, 25810123, 92309358937833238219] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s59 (pc s1709 (pc pr_25810123 (pc pr_92309358937833238219 pn)))))))

def pr_6533617 : Nat.Prime 6533617 :=
  lucas_w 6533617 5 2 4 [2, 3, 79, 1723] (by decide +kernel) (pc s2 (pc s3 (pc s79 (pc s1723 pn))))

def pr_169957 : Nat.Prime 169957 :=
  lucas_w 169957 2 2 2 [2, 3, 4721] (by decide +kernel) (pc s2 (pc s3 (pc s4721 pn)))

def pr_628261 : Nat.Prime 628261 :=
  lucas_w 628261 6 2 2 [2, 3, 5, 37, 283] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s37 (pc s283 pn)))))

def pr_7377040663 : Nat.Prime 7377040663 :=
  lucas_w 7377040663 3 3 1 [2, 3, 19, 103, 628261] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s103 (pc pr_628261 pn)))))

def pr_46166864178937015825651 : Nat.Prime 46166864178937015825651 :=
  lucas_w 46166864178937015825651 10 5 2 [2, 3, 5, 47, 1741, 169957, 7377040663] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s47 (pc s1741 (pc pr_169957 (pc pr_7377040663 pn)))))))

def pr_1016572313 : Nat.Prime 1016572313 :=
  lucas_w 1016572313 3 2 3 [2, 7, 1747, 10391] (by decide +kernel) (pc s2 (pc s7 (pc s1747 (pc s10391 pn))))

def pr_238221319860577 : Nat.Prime 238221319860577 :=
  lucas_w 238221319860577 47 3 6 [2, 3, 13, 17, 43, 613, 1753] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s17 (pc s43 (pc s613 (pc s1753 pn)))))))

def pr_5160409 : Nat.Prime 5160409 :=
  lucas_w 5160409 13 2 3 [2, 3, 11, 1777] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s1777 pn))))

def pr_1766043252769 : Nat.Prime 1766043252769 :=
  lucas_w 1766043252769 7 3 5 [2, 3, 127, 1801, 80429] (by decide +kernel) (pc s2 (pc s3 (pc s127 (pc s1801 (pc s80429 pn)))))

def pr_239827826219 : Nat.Prime 239827826219 :=
  lucas_w 239827826219 6 3 1 [2, 29, 1327, 1669, 1867] (by decide +kernel) (pc s2 (pc s29 (pc s1327 (pc s1669 (pc s1867 pn)))))

def pr_3997130437 : Nat.Prime 3997130437 :=
  lucas_w 3997130437 2 2 3 [2, 3, 13, 29, 127, 773] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s29 (pc s127 (pc s773 pn))))))

def pr_123619 : Nat.Prime 123619 :=
  lucas_w 123619 10 2 1 [2, 3, 11, 1873] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s1873 pn))))

def pr_499327 : Nat.Prime 499327 :=
  lucas_w 499327 5 2 1 [2, 3, 83221] (by decide +kernel) (pc s2 (pc s3 (pc s83221 pn)))

def pr_29991576929 : Nat.Prime 29991576929 :=
  lucas_w 29991576929 3 3 5 [2, 1877, 499327] (by decide +kernel) (pc s2 (pc s1877 (pc pr_499327 pn)))

def pr_2694661 : Nat.Prime 2694661 :=
  lucas_w 2694661 10 2 2 [2, 3, 5, 97, 463] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s97 (pc s463 pn)))))

def pr_1347331 : Nat.Prime 1347331 :=
  lucas_w 1347331 2 2 1 [2, 3, 5, 97, 463] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s97 (pc s463 pn)))))

def pr_4371516049 : Nat.Prime 4371516049 :=
  lucas_w 4371516049 7 3 4 [2, 3, 19, 1879, 2551] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s1879 (pc s2551 pn)))))

def pr_3832417 : Nat.Prime 3832417 :=
  lucas_w 3832417 11 2 5 [2, 3, 7, 1901] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s1901 pn))))

def pr_977101033 : Nat.Prime 977101033 :=
  lucas_w 977101033 5 2 3 [2, 3, 37, 577, 1907] (by decide +kernel) (pc s2 (pc s3 (pc s37 (pc s577 (pc s1907 pn)))))

def pr_229561 : Nat.Prime 229561 :=
  lucas_w 229561 7 2 3 [2, 3, 5, 1913] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1913 pn))))

def pr_114781 : Nat.Prime 114781 :=
  lucas_w 114781 6 2 2 [2, 3, 5, 1913] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1913 pn))))

def pr_234121 : Nat.Prime 234121 :=
  lucas_w 234121 14 2 3 [2, 3, 5, 1951] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1951 pn))))

def pr_36222812839099 : Nat.Prime 36222812839099 :=
  lucas_w 36222812839099 3 3 2 [2, 3, 41, 1993, 2897, 8501] (by decide +kernel) (pc s2 (pc s3 (pc s41 (pc s1993 (pc s2897 (pc s8501 pn))))))

def pr_6326497 : Nat.Prime 6326497 :=
  lucas_w 6326497 5 2 5 [2, 3, 11, 1997] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s1997 pn))))

def pr_3163249 : Nat.Prime 3163249 :=
  lucas_w 3163249 7 2 4 [2, 3, 11, 1997] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s1997 pn))))

def pr_242773 : Nat.Prime 242773 :=
  lucas_w 242773 2 2 2 [2, 3, 20231] (by decide +kernel) (pc s2 (pc s3 (pc s20231 pn)))

def pr_8332469771 : Nat.Prime 8332469771 :=
  lucas_w 8332469771 2 3 1 [2, 5, 41, 839, 24223] (by decide +kernel) (pc s2 (pc s5 (pc s41 (pc s839 (pc s24223 pn)))))

def pr_149239540543549140033403 : Nat.Prime 149239540543549140033403 :=
  lucas_w 149239540543549140033403 3 5 1 [2, 3, 1999, 6151, 242773, 8332469771] (by decide +kernel) (pc s2 (pc s3 (pc s1999 (pc s6151 (pc pr_242773 (pc pr_8332469771 pn))))))

def pr_222717577 : Nat.Prime 222717577 :=
  lucas_w 222717577 5 2 3 [2, 3, 41, 113, 2003] (by decide +kernel) (pc s2 (pc s3 (pc s41 (pc s113 (pc s2003 pn)))))

def pr_5752390099 : Nat.Prime 5752390099 :=
  lucas_w 5752390099 7 3 1 [2, 3, 7, 13, 2039, 5167] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s13 (pc s2039 (pc s5167 pn))))))

def pr_3279677 : Nat.Prime 3279677 :=
  lucas_w 3279677 2 2 2 [2, 31, 26449] (by decide +kernel) (pc s2 (pc s31 (pc s26449 pn)))

def pr_13466353763 : Nat.Prime 13466353763 :=
  lucas_w 13466353763 5 3 1 [2, 2053, 3279677] (by decide +kernel) (pc s2 (pc s2053 (pc pr_3279677 pn)))

def pr_144241 : Nat.Prime 144241 :=
  lucas_w 144241 13 2 4 [2, 3, 5, 601] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s601 pn))))

def pr_1442411 : Nat.Prime 1442411 :=
  lucas_w 1442411 2 2 1 [2, 5, 144241] (by decide +kernel) (pc s2 (pc s5 (pc pr_144241 pn)))

def pr_2884823 : Nat.Prime 2884823 :=
  lucas_w 2884823 5 2 1 [2, 1442411] (by decide +kernel) (pc s2 (pc pr_1442411 pn))

def pr_104616593 : Nat.Prime 104616593 :=
  lucas_w 104616593 3 2 4 [2, 43, 73, 2083] (by decide +kernel) (pc s2 (pc s43 (pc s73 (pc s2083 pn))))

def pr_109661 : Nat.Prime 109661 :=
  lucas_w 109661 3 2 2 [2, 5, 5483] (by decide +kernel) (pc s2 (pc s5 (pc s5483 pn)))

def pr_21788441291815605721 : Nat.Prime 21788441291815605721 :=
  lucas_w 21788441291815605721 7 5 3 [2, 3, 5, 181, 269, 353, 419, 2087, 4027] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s181 (pc s269 (pc s353 (pc s419 (pc s2087 (pc s4027 pn)))))))))

def pr_76106449 : Nat.Prime 76106449 :=
  lucas_w 76106449 21 2 4 [2, 3, 11, 23, 2089] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s23 (pc s2089 pn)))))

def pr_119783 : Nat.Prime 119783 :=
  lucas_w 119783 5 2 1 [2, 13, 17, 271] (by decide +kernel) (pc s2 (pc s13 (pc s17 (pc s271 pn))))

def pr_3114359 : Nat.Prime 3114359 :=
  lucas_w 3114359 17 2 1 [2, 13, 119783] (by decide +kernel) (pc s2 (pc s13 (pc pr_119783 pn)))

def pr_788929421881 : Nat.Prime 788929421881 :=
  lucas_w 788929421881 7 3 3 [2, 3, 5, 2111, 3114359] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2111 (pc pr_3114359 pn)))))

def pr_269664737 : Nat.Prime 269664737 :=
  lucas_w 269664737 3 2 5 [2, 11, 29, 26417] (by decide +kernel) (pc s2 (pc s11 (pc s29 (pc s26417 pn))))

def pr_1782713794732903616473 : Nat.Prime 1782713794732903616473 :=
  lucas_w 1782713794732903616473 13 5 3 [2, 3, 7, 29, 83, 2113, 2579, 269664737] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s29 (pc s83 (pc s2113 (pc s2579 (pc pr_269664737 pn))))))))

def pr_134921 : Nat.Prime 134921 :=
  lucas_w 134921 3 2 3 [2, 5, 3373] (by decide +kernel) (pc s2 (pc s5 (pc s3373 pn)))

def pr_18888941 : Nat.Prime 18888941 :=
  lucas_w 18888941 2 2 2 [2, 5, 7, 134921] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc pr_134921 pn))))

def pr_3148157 : Nat.Prime 3148157 :=
  lucas_w 3148157 2 2 2 [2, 11, 71549] (by decide +kernel) (pc s2 (pc s11 (pc s71549 pn)))

def pr_461382811 : Nat.Prime 461382811 :=
  lucas_w 461382811 12 2 1 [2, 3, 5, 7, 1031, 2131] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s1031 (pc s2131 pn))))))

def pr_10485973 : Nat.Prime 10485973 :=
  lucas_w 10485973 5 2 2 [2, 3, 7, 41611] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s41611 pn))))

def pr_452857 : Nat.Prime 452857 :=
  lucas_w 452857 5 2 3 [2, 3, 18869] (by decide +kernel) (pc s2 (pc s3 (pc s18869 pn)))

def pr_18114281 : Nat.Prime 18114281 :=
  lucas_w 18114281 3 2 3 [2, 5, 452857] (by decide +kernel) (pc s2 (pc s5 (pc pr_452857 pn)))

def pr_701196897854659 : Nat.Prime 701196897854659 :=
  lucas_w 701196897854659 3 4 1 [2, 3, 2137, 3019, 18114281] (by decide +kernel) (pc s2 (pc s3 (pc s2137 (pc s3019 (pc pr_18114281 pn)))))

def pr_234893 : Nat.Prime 234893 :=
  lucas_w 234893 2 2 2 [2, 7, 8389] (by decide +kernel) (pc s2 (pc s7 (pc s8389 pn)))

def pr_469787 : Nat.Prime 469787 :=
  lucas_w 469787 2 2 1 [2, 234893] (by decide +kernel) (pc s2 (pc pr_234893 pn))

def pr_35059844892733 : Nat.Prime 35059844892733 :=
  lucas_w 35059844892733 2 3 2 [2, 3, 11, 71, 7963, 469787] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s71 (pc s7963 (pc pr_469787 pn))))))

def pr_115734859 : Nat.Prime 115734859 :=
  lucas_w 115734859 11 2 1 [2, 3, 2143, 9001] (by decide +kernel) (pc s2 (pc s3 (pc s2143 (pc s9001 pn))))

def pr_1240799816297 : Nat.Prime 1240799816297 :=
  lucas_w 1240799816297 3 3 3 [2, 17, 101, 2161, 41801] (by decide +kernel) (pc s2 (pc s17 (pc s101 (pc s2161 (pc s41801 pn)))))

def pr_104593 : Nat.Prime 104593 :=
  lucas_w 104593 5 2 4 [2, 3, 2179] (by decide +kernel) (pc s2 (pc s3 (pc s2179 pn)))

def pr_119179 : Nat.Prime 119179 :=
  lucas_w 119179 3 2 3 [2, 3, 2207] (by decide +kernel) (pc s2 (pc s3 (pc s2207 pn)))

def pr_1020541 : Nat.Prime 1020541 :=
  lucas_w 1020541 2 2 2 [2, 3, 5, 73, 233] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s73 (pc s233 pn)))))

def pr_10205411 : Nat.Prime 10205411 :=
  lucas_w 10205411 2 2 1 [2, 5, 1020541] (by decide +kernel) (pc s2 (pc s5 (pc pr_1020541 pn)))

def pr_14884873 : Nat.Prime 14884873 :=
  lucas_w 14884873 5 2 3 [2, 3, 277, 2239] (by decide +kernel) (pc s2 (pc s3 (pc s277 (pc s2239 pn))))

def pr_214788717391 : Nat.Prime 214788717391 :=
  lucas_w 214788717391 3 3 1 [2, 3, 5, 13, 37, 14884873] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s13 (pc s37 (pc pr_14884873 pn))))))

def pr_5353011665303153062858471813 : Nat.Prime 5353011665303153062858471813 :=
  lucas_w 5353011665303153062858471813 2 6 2 [2, 3, 13, 1049, 14923, 10205411, 214788717391] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s1049 (pc s14923 (pc pr_10205411 (pc pr_214788717391 pn)))))))

def pr_2687770147049092830230886939357703599881 : Nat.Prime 2687770147049092830230886939357703599881 :=
  lucas_w 2687770147049092830230886939357703599881 3 9 3 [2, 5, 463, 2213, 12251, 5353011665303153062858471813] (by decide +kernel) (pc s2 (pc s5 (pc s463 (pc s2213 (pc s12251 (pc pr_5353011665303153062858471813 pn))))))

def pr_389981 : Nat.Prime 389981 :=
  lucas_w 389981 2 2 2 [2, 5, 17, 31, 37] (by decide +kernel) (pc s2 (pc s5 (pc s17 (pc s31 (pc s37 pn)))))

def pr_18719089 : Nat.Prime 18719089 :=
  lucas_w 18719089 43 2 4 [2, 3, 389981] (by decide +kernel) (pc s2 (pc s3 (pc pr_389981 pn)))

def pr_1188529 : Nat.Prime 1188529 :=
  lucas_w 1188529 7 2 4 [2, 3, 11, 2251] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s2251 pn))))

def pr_862219 : Nat.Prime 862219 :=
  lucas_w 862219 15 2 3 [2, 3, 7, 2281] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s2281 pn))))

def pr_140623057 : Nat.Prime 140623057 :=
  lucas_w 140623057 15 2 4 [2, 3, 7, 61, 2287] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s61 (pc s2287 pn)))))

def pr_3057023 : Nat.Prime 3057023 :=
  lucas_w 3057023 5 2 1 [2, 23, 66457] (by decide +kernel) (pc s2 (pc s23 (pc s66457 pn)))

def pr_2261309 : Nat.Prime 2261309 :=
  lucas_w 2261309 2 2 2 [2, 7, 80761] (by decide +kernel) (pc s2 (pc s7 (pc s80761 pn)))

def pr_4522619 : Nat.Prime 4522619 :=
  lucas_w 4522619 2 2 1 [2, 2261309] (by decide +kernel) (pc s2 (pc pr_2261309 pn))

def pr_36180953 : Nat.Prime 36180953 :=
  lucas_w 36180953 3 2 3 [2, 4522619] (by decide +kernel) (pc s2 (pc pr_4522619 pn))

def pr_4073213087 : Nat.Prime 4073213087 :=
  lucas_w 4073213087 5 2 1 [2, 647, 1123, 2803] (by decide +kernel) (pc s2 (pc s647 (pc s1123 (pc s2803 pn))))

def pr_2957152701163 : Nat.Prime 2957152701163 :=
  lucas_w 2957152701163 2 3 2 [2, 3, 11, 4073213087] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc pr_4073213087 pn))))

def pr_2114915077950180394705532593 : Nat.Prime 2114915077950180394705532593 :=
  lucas_w 2114915077950180394705532593 7 6 4 [2, 3, 43, 61, 157, 36180953, 2957152701163] (by decide +kernel) (pc s2 (pc s3 (pc s43 (pc s61 (pc s157 (pc pr_36180953 (pc pr_2957152701163 pn)))))))

def pr_123738783396358829105652920689392586364083 : Nat.Prime 123738783396358829105652920689392586364083 :=
  lucas_w 123738783396358829105652920689392586364083 3 9 1 [2, 3, 449, 2039, 2297, 4637, 2114915077950180394705532593] (by decide +kernel) (pc s2 (pc s3 (pc s449 (pc s2039 (pc s2297 (pc s4637 (pc pr_2114915077950180394705532593 pn)))))))

def pr_80408617 : Nat.Prime 80408617 :=
  lucas_w 80408617 5 2 3 [2, 3, 1451, 2309] (by decide +kernel) (pc s2 (pc s3 (pc s1451 (pc s2309 pn))))

def pr_156437 : Nat.Prime 156437 :=
  lucas_w 156437 2 2 2 [2, 7, 37, 151] (by decide +kernel) (pc s2 (pc s7 (pc s37 (pc s151 pn))))

def pr_10445424193 : Nat.Prime 10445424193 :=
  lucas_w 10445424193 11 3 6 [2, 3, 7, 19, 59, 2311] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s19 (pc s59 (pc s2311 pn))))))

def pr_113809 : Nat.Prime 113809 :=
  lucas_w 113809 14 2 4 [2, 3, 2371] (by decide +kernel) (pc s2 (pc s3 (pc s2371 pn)))

def pr_137867 : Nat.Prime 137867 :=
  lucas_w 137867 5 2 1 [2, 29, 2377] (by decide +kernel) (pc s2 (pc s29 (pc s2377 pn)))

def pr_35239177 : Nat.Prime 35239177 :=
  lucas_w 35239177 15 2 3 [2, 3, 7, 29, 2411] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s29 (pc s2411 pn)))))

def pr_1355353 : Nat.Prime 1355353 :=
  lucas_w 1355353 5 2 3 [2, 3, 56473] (by decide +kernel) (pc s2 (pc s3 (pc s56473 pn)))

def pr_20599336897 : Nat.Prime 20599336897 :=
  lucas_w 20599336897 5 3 6 [2, 3, 2417, 44389] (by decide +kernel) (pc s2 (pc s3 (pc s2417 (pc s44389 pn))))

def pr_909473051 : Nat.Prime 909473051 :=
  lucas_w 909473051 6 2 2 [2, 5, 2423, 7507] (by decide +kernel) (pc s2 (pc s5 (pc s2423 (pc s7507 pn))))

def pr_75789421 : Nat.Prime 75789421 :=
  lucas_w 75789421 2 2 2 [2, 3, 5, 7, 31, 5821] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s31 (pc s5821 pn))))))

def pr_37894711 : Nat.Prime 37894711 :=
  lucas_w 37894711 3 2 1 [2, 3, 5, 7, 31, 5821] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s31 (pc s5821 pn))))))

def pr_789473 : Nat.Prime 789473 :=
  lucas_w 789473 3 2 5 [2, 24671] (by decide +kernel) (pc s2 (pc s24671 pn))

def pr_4736839 : Nat.Prime 4736839 :=
  lucas_w 4736839 7 2 1 [2, 3, 789473] (by decide +kernel) (pc s2 (pc s3 (pc pr_789473 pn)))

def pr_8970433 : Nat.Prime 8970433 :=
  lucas_w 8970433 5 2 6 [2, 3, 19, 2459] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s2459 pn))))

def pr_203873 : Nat.Prime 203873 :=
  lucas_w 203873 3 2 5 [2, 23, 277] (by decide +kernel) (pc s2 (pc s23 (pc s277 pn)))

def pr_407747 : Nat.Prime 407747 :=
  lucas_w 407747 2 2 1 [2, 203873] (by decide +kernel) (pc s2 (pc pr_203873 pn))

def pr_358480102021 : Nat.Prime 358480102021 :=
  lucas_w 358480102021 7 3 2 [2, 3, 5, 103, 751, 77239] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s103 (pc s751 (pc s77239 pn))))))

def pr_35583200950737087301 : Nat.Prime 35583200950737087301 :=
  lucas_w 35583200950737087301 6 5 2 [2, 3, 5, 17, 19463, 358480102021] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s17 (pc s19463 (pc pr_358480102021 pn))))))

def pr_3511350269818735774862681 : Nat.Prime 3511350269818735774862681 :=
  lucas_w 3511350269818735774862681 3 6 3 [2, 5, 2467, 35583200950737087301] (by decide +kernel) (pc s2 (pc s5 (pc s2467 (pc pr_35583200950737087301 pn))))

def pr_19051993 : Nat.Prime 19051993 :=
  lucas_w 19051993 5 2 3 [2, 3, 107, 2473] (by decide +kernel) (pc s2 (pc s3 (pc s107 (pc s2473 pn))))

def pr_732769 : Nat.Prime 732769 :=
  lucas_w 732769 19 2 5 [2, 3, 17, 449] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s449 pn))))

def pr_11314249 : Nat.Prime 11314249 :=
  lucas_w 11314249 13 2 3 [2, 3, 11, 17, 2521] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s17 (pc s2521 pn)))))

def pr_1401529 : Nat.Prime 1401529 :=
  lucas_w 1401529 7 2 3 [2, 3, 23, 2539] (by decide +kernel) (pc s2 (pc s3 (pc s23 (pc s2539 pn))))

def pr_3321403 : Nat.Prime 3321403 :=
  lucas_w 3321403 5 2 1 [2, 3, 7, 31, 2551] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s31 (pc s2551 pn)))))

def pr_2910853003 : Nat.Prime 2910853003 :=
  lucas_w 2910853003 3 2 1 [2, 3, 337, 563, 2557] (by decide +kernel) (pc s2 (pc s3 (pc s337 (pc s563 (pc s2557 pn)))))

def pr_23474621 : Nat.Prime 23474621 :=
  lucas_w 23474621 3 2 2 [2, 5, 13, 17, 47, 113] (by decide +kernel) (pc s2 (pc s5 (pc s13 (pc s17 (pc s47 (pc s113 pn))))))

def pr_20946695947 : Nat.Prime 20946695947 :=
  lucas_w 20946695947 3 3 1 [2, 3, 11, 347, 353, 2591] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s347 (pc s353 (pc s2591 pn))))))

def pr_65390382907 : Nat.Prime 65390382907 :=
  lucas_w 65390382907 3 3 1 [2, 3, 349, 2593, 12043] (by decide +kernel) (pc s2 (pc s3 (pc s349 (pc s2593 (pc s12043 pn)))))

def pr_1889677 : Nat.Prime 1889677 :=
  lucas_w 1889677 2 2 3 [2, 3, 17497] (by decide +kernel) (pc s2 (pc s3 (pc s17497 pn)))

def pr_22665334537 : Nat.Prime 22665334537 :=
  lucas_w 22665334537 7 3 3 [2, 3, 13, 19, 487, 2617] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s19 (pc s487 (pc s2617 pn))))))

def pr_43604081609419 : Nat.Prime 43604081609419 :=
  lucas_w 43604081609419 7 3 4 [2, 3, 11, 2423, 2621, 3853] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s2423 (pc s2621 (pc s3853 pn))))))

def pr_2701459 : Nat.Prime 2701459 :=
  lucas_w 2701459 3 2 3 [2, 3, 19, 2633] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s2633 pn))))

def pr_1211593 : Nat.Prime 1211593 :=
  lucas_w 1211593 5 2 3 [2, 3, 19, 2657] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s2657 pn))))

def pr_56912491481 : Nat.Prime 56912491481 :=
  lucas_w 56912491481 7 3 3 [2, 5, 13, 2659, 41161] (by decide +kernel) (pc s2 (pc s5 (pc s13 (pc s2659 (pc s41161 pn)))))

def pr_673091 : Nat.Prime 673091 :=
  lucas_w 673091 2 2 1 [2, 5, 11, 29, 211] (by decide +kernel) (pc s2 (pc s5 (pc s11 (pc s29 (pc s211 pn)))))

def pr_18110827228633 : Nat.Prime 18110827228633 :=
  lucas_w 18110827228633 7 3 3 [2, 3, 421, 2663, 673091] (by decide +kernel) (pc s2 (pc s3 (pc s421 (pc s2663 (pc pr_673091 pn)))))

def pr_1282081 : Nat.Prime 1282081 :=
  lucas_w 1282081 14 2 5 [2, 3, 5, 2671] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2671 pn))))

def pr_8105509 : Nat.Prime 8105509 :=
  lucas_w 8105509 6 2 5 [2, 3, 31, 269] (by decide +kernel) (pc s2 (pc s3 (pc s31 (pc s269 pn))))

def pr_98771333443337 : Nat.Prime 98771333443337 :=
  lucas_w 98771333443337 3 3 3 [2, 569, 2677, 8105509] (by decide +kernel) (pc s2 (pc s569 (pc s2677 (pc pr_8105509 pn))))

def pr_1474901 : Nat.Prime 1474901 :=
  lucas_w 1474901 2 2 3 [2, 5, 7, 43] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc s43 pn))))

def pr_2949803 : Nat.Prime 2949803 :=
  lucas_w 2949803 2 2 1 [2, 1474901] (by decide +kernel) (pc s2 (pc pr_1474901 pn))

def pr_16461888907223 : Nat.Prime 16461888907223 :=
  lucas_w 16461888907223 5 3 1 [2, 11, 23, 41, 269, 2949803] (by decide +kernel) (pc s2 (pc s11 (pc s23 (pc s41 (pc s269 (pc pr_2949803 pn))))))

def pr_250398288859 : Nat.Prime 250398288859 :=
  lucas_w 250398288859 10 3 1 [2, 3, 41, 73, 2683, 5197] (by decide +kernel) (pc s2 (pc s3 (pc s41 (pc s73 (pc s2683 (pc s5197 pn))))))

def pr_291160801 : Nat.Prime 291160801 :=
  lucas_w 291160801 33 2 5 [2, 3, 5, 7, 53, 109] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s53 (pc s109 pn))))))

def pr_24397971019 : Nat.Prime 24397971019 :=
  lucas_w 24397971019 3 3 1 [2, 3, 61, 2713, 24571] (by decide +kernel) (pc s2 (pc s3 (pc s61 (pc s2713 (pc s24571 pn)))))

def pr_6739771 : Nat.Prime 6739771 :=
  lucas_w 6739771 2 2 1 [2, 3, 5, 271, 829] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s271 (pc s829 pn)))))

def pr_1309921 : Nat.Prime 1309921 :=
  lucas_w 1309921 11 2 5 [2, 3, 5, 2729] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2729 pn))))

def pr_551919675313 : Nat.Prime 551919675313 :=
  lucas_w 551919675313 5 3 5 [2, 3, 59, 881, 2731] (by decide +kernel) (pc s2 (pc s3 (pc s59 (pc s881 (pc s2731 pn)))))

def pr_6487732891332257 : Nat.Prime 6487732891332257 :=
  lucas_w 6487732891332257 3 4 5 [2, 163, 173, 457, 503, 31277] (by decide +kernel) (pc s2 (pc s163 (pc s173 (pc s457 (pc s503 (pc s31277 pn))))))

def pr_3566955543654474898601 : Nat.Prime 3566955543654474898601 :=
  lucas_w 3566955543654474898601 7 5 3 [2, 5, 2749, 6487732891332257] (by decide +kernel) (pc s2 (pc s5 (pc s2749 (pc pr_6487732891332257 pn))))

def pr_59983201 : Nat.Prime 59983201 :=
  lucas_w 59983201 7 2 5 [2, 3, 5, 2777] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2777 pn))))

def pr_236897 : Nat.Prime 236897 :=
  lucas_w 236897 3 2 5 [2, 11, 673] (by decide +kernel) (pc s2 (pc s11 (pc s673 pn)))

def pr_154417 : Nat.Prime 154417 :=
  lucas_w 154417 10 2 4 [2, 3, 3217] (by decide +kernel) (pc s2 (pc s3 (pc s3217 pn)))

def pr_1544171 : Nat.Prime 1544171 :=
  lucas_w 1544171 6 2 1 [2, 5, 154417] (by decide +kernel) (pc s2 (pc s5 (pc pr_154417 pn)))

def pr_880177471 : Nat.Prime 880177471 :=
  lucas_w 880177471 3 2 1 [2, 3, 5, 19, 1544171] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s19 (pc pr_1544171 pn)))))

def pr_31403068261945627123 : Nat.Prime 31403068261945627123 :=
  lucas_w 31403068261945627123 3 5 3 [2, 3, 2789, 236897, 880177471] (by decide +kernel) (pc s2 (pc s3 (pc s2789 (pc pr_236897 (pc pr_880177471 pn)))))

def pr_67162327 : Nat.Prime 67162327 :=
  lucas_w 67162327 3 2 1 [2, 3, 7, 11, 37, 3929] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s11 (pc s37 (pc s3929 pn))))))

def pr_4421295986411 : Nat.Prime 4421295986411 :=
  lucas_w 4421295986411 2 3 1 [2, 5, 29, 227, 67162327] (by decide +kernel) (pc s2 (pc s5 (pc s29 (pc s227 (pc pr_67162327 pn)))))

def pr_28865041 : Nat.Prime 28865041 :=
  lucas_w 28865041 19 2 4 [2, 3, 5, 43, 2797] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s43 (pc s2797 pn)))))

def pr_244619 : Nat.Prime 244619 :=
  lucas_w 244619 2 2 1 [2, 11, 11119] (by decide +kernel) (pc s2 (pc s11 (pc s11119 pn)))

def pr_911833932313 : Nat.Prime 911833932313 :=
  lucas_w 911833932313 7 3 3 [2, 3, 17, 317, 839, 2801] (by decide +kernel) (pc s2 (pc s3 (pc s17 (pc s317 (pc s839 (pc s2801 pn))))))

def pr_353179 : Nat.Prime 353179 :=
  lucas_w 353179 10 2 2 [2, 3, 7, 2803] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s2803 pn))))

def pr_168481 : Nat.Prime 168481 :=
  lucas_w 168481 7 2 5 [2, 3, 5, 13] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s13 pn))))

def pr_11455360153 : Nat.Prime 11455360153 :=
  lucas_w 11455360153 5 3 3 [2, 3, 2833, 168481] (by decide +kernel) (pc s2 (pc s3 (pc s2833 (pc pr_168481 pn))))

def pr_83347457 : Nat.Prime 83347457 :=
  lucas_w 83347457 3 2 11 [2, 40697] (by decide +kernel) (pc s2 (pc s40697 pn))

def pr_69681892131211571 : Nat.Prime 69681892131211571 :=
  lucas_w 69681892131211571 6 4 1 [2, 5, 7, 2843, 4201, 83347457] (by decide +kernel) (pc s2 (pc s5 (pc s7 (pc s2843 (pc s4201 (pc pr_83347457 pn))))))

def pr_33369463 : Nat.Prime 33369463 :=
  lucas_w 33369463 6 2 3 [2, 3, 7, 43, 2053] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s43 (pc s2053 pn)))))

def pr_3019669445797 : Nat.Prime 3019669445797 :=
  lucas_w 3019669445797 2 3 2 [2, 3, 7541, 33369463] (by decide +kernel) (pc s2 (pc s3 (pc s7541 (pc pr_33369463 pn))))

def pr_342841 : Nat.Prime 342841 :=
  lucas_w 342841 13 2 3 [2, 3, 5, 2857] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2857 pn))))

def pr_8171017 : Nat.Prime 8171017 :=
  lucas_w 8171017 5 2 3 [2, 3, 7, 17, 2861] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 (pc s2861 pn)))))

def pr_1079671 : Nat.Prime 1079671 :=
  lucas_w 1079671 3 2 1 [2, 3, 5, 17, 29, 73] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s17 (pc s29 (pc s73 pn))))))

def pr_997547 : Nat.Prime 997547 :=
  lucas_w 997547 2 2 1 [2, 11, 45343] (by decide +kernel) (pc s2 (pc s11 (pc s45343 pn)))

def pr_5985283 : Nat.Prime 5985283 :=
  lucas_w 5985283 3 2 1 [2, 3, 997547] (by decide +kernel) (pc s2 (pc s3 (pc pr_997547 pn)))

def pr_395028679 : Nat.Prime 395028679 :=
  lucas_w 395028679 3 2 1 [2, 3, 11, 5985283] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc pr_5985283 pn))))

def pr_1580114717 : Nat.Prime 1580114717 :=
  lucas_w 1580114717 2 2 2 [2, 395028679] (by decide +kernel) (pc s2 (pc pr_395028679 pn))

def pr_31602294341 : Nat.Prime 31602294341 :=
  lucas_w 31602294341 2 3 2 [2, 5, 1580114717] (by decide +kernel) (pc s2 (pc s5 (pc pr_1580114717 pn)))

def pr_25414205653981199156107 : Nat.Prime 25414205653981199156107 :=
  lucas_w 25414205653981199156107 3 5 1 [2, 3, 43, 2887, 1079671, 31602294341] (by decide +kernel) (pc s2 (pc s3 (pc s43 (pc s2887 (pc pr_1079671 (pc pr_31602294341 pn))))))

def pr_486697 : Nat.Prime 486697 :=
  lucas_w 486697 5 2 3 [2, 3, 7, 2897] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s2897 pn))))

def pr_1648837 : Nat.Prime 1648837 :=
  lucas_w 1648837 5 2 4 [2, 3, 7, 727] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s727 pn))))

def pr_165875529973286227718803 : Nat.Prime 165875529973286227718803 :=
  lucas_w 165875529973286227718803 3 5 1 [2, 3, 41, 1153, 2917, 4243, 28657, 1648837] (by decide +kernel) (pc s2 (pc s3 (pc s41 (pc s1153 (pc s2917 (pc s4243 (pc s28657 (pc pr_1648837 pn))))))))

def pr_23074658801 : Nat.Prime 23074658801 :=
  lucas_w 23074658801 3 3 4 [2, 5, 2963, 19469] (by decide +kernel) (pc s2 (pc s5 (pc s2963 (pc s19469 pn))))

def pr_628865200190011 : Nat.Prime 628865200190011 :=
  lucas_w 628865200190011 3 4 1 [2, 3, 5, 7, 67, 191, 269, 293, 2969] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s67 (pc s191 (pc s269 (pc s293 (pc s2969 pn)))))))))

def pr_2632632811 : Nat.Prime 2632632811 :=
  lucas_w 2632632811 7 2 1 [2, 3, 5, 2971, 29537] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s2971 (pc s29537 pn)))))

def pr_658158203 : Nat.Prime 658158203 :=
  lucas_w 658158203 2 2 1 [2, 13, 23, 47, 23417] (by decide +kernel) (pc s2 (pc s13 (pc s23 (pc s47 (pc s23417 pn)))))

def pr_744391 : Nat.Prime 744391 :=
  lucas_w 744391 3 2 4 [2, 3, 5, 919] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s919 pn))))

def pr_4464857219 : Nat.Prime 4464857219 :=
  lucas_w 4464857219 6 3 1 [2, 2999, 744391] (by decide +kernel) (pc s2 (pc s2999 (pc pr_744391 pn)))

def pr_46935641 : Nat.Prime 46935641 :=
  lucas_w 46935641 21 2 3 [2, 5, 17, 23, 3001] (by decide +kernel) (pc s2 (pc s5 (pc s17 (pc s23 (pc s3001 pn)))))

def pr_596179 : Nat.Prime 596179 :=
  lucas_w 596179 10 2 2 [2, 3, 11, 3011] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s3011 pn))))

def pr_9872131 : Nat.Prime 9872131 :=
  lucas_w 9872131 10 2 1 [2, 3, 5, 109, 3019] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s109 (pc s3019 pn)))))

def pr_2400600577 : Nat.Prime 2400600577 :=
  lucas_w 2400600577 10 2 9 [2, 3, 11, 47, 3023] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s47 (pc s3023 pn)))))

def pr_1200300289 : Nat.Prime 1200300289 :=
  lucas_w 1200300289 7 2 8 [2, 3, 11, 47, 3023] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s47 (pc s3023 pn)))))

def pr_8573573 : Nat.Prime 8573573 :=
  lucas_w 8573573 2 2 2 [2, 7, 23, 13313] (by decide +kernel) (pc s2 (pc s7 (pc s23 (pc s13313 pn))))

def pr_17147147 : Nat.Prime 17147147 :=
  lucas_w 17147147 2 2 1 [2, 8573573] (by decide +kernel) (pc s2 (pc pr_8573573 pn))

def pr_1428929 : Nat.Prime 1428929 :=
  lucas_w 1428929 3 2 6 [2, 83, 269] (by decide +kernel) (pc s2 (pc s83 (pc s269 pn)))

def pr_2025307 : Nat.Prime 2025307 :=
  lucas_w 2025307 3 2 2 [2, 3, 37, 3041] (by decide +kernel) (pc s2 (pc s3 (pc s37 (pc s3041 pn))))

def pr_506327 : Nat.Prime 506327 :=
  lucas_w 506327 5 2 1 [2, 383, 661] (by decide +kernel) (pc s2 (pc s383 (pc s661 pn)))

def pr_347587 : Nat.Prime 347587 :=
  lucas_w 347587 5 2 1 [2, 3, 19, 3049] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s3049 pn))))

def pr_645313 : Nat.Prime 645313 :=
  lucas_w 645313 5 2 6 [2, 3, 3361] (by decide +kernel) (pc s2 (pc s3 (pc s3361 pn)))

def pr_6453131 : Nat.Prime 6453131 :=
  lucas_w 6453131 6 2 1 [2, 5, 645313] (by decide +kernel) (pc s2 (pc s5 (pc pr_645313 pn)))

def pr_62068529225246443 : Nat.Prime 62068529225246443 :=
  lucas_w 62068529225246443 3 4 1 [2, 3, 71, 3079, 7333, 6453131] (by decide +kernel) (pc s2 (pc s3 (pc s71 (pc s3079 (pc s7333 (pc pr_6453131 pn))))))

def pr_882003139 : Nat.Prime 882003139 :=
  lucas_w 882003139 3 2 1 [2, 3, 3083, 47681] (by decide +kernel) (pc s2 (pc s3 (pc s3083 (pc s47681 pn))))

def pr_3564017 : Nat.Prime 3564017 :=
  lucas_w 3564017 3 2 4 [2, 17, 13103] (by decide +kernel) (pc s2 (pc s17 (pc s13103 pn)))

def pr_456194177 : Nat.Prime 456194177 :=
  lucas_w 456194177 3 2 7 [2, 3564017] (by decide +kernel) (pc s2 (pc pr_3564017 pn))

def pr_127647692666371 : Nat.Prime 127647692666371 :=
  lucas_w 127647692666371 13 3 2 [2, 3, 5, 3109, 456194177] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s3109 (pc pr_456194177 pn)))))

def pr_67230503 : Nat.Prime 67230503 :=
  lucas_w 67230503 5 2 1 [2, 4373, 7687] (by decide +kernel) (pc s2 (pc s4373 (pc s7687 pn)))

def pr_3365683 : Nat.Prime 3365683 :=
  lucas_w 3365683 2 2 3 [2, 3, 23, 29] (by decide +kernel) (pc s2 (pc s3 (pc s23 (pc s29 pn))))

def pr_5270659579 : Nat.Prime 5270659579 :=
  lucas_w 5270659579 2 3 3 [2, 3, 29, 3365683] (by decide +kernel) (pc s2 (pc s3 (pc s29 (pc pr_3365683 pn))))

def pr_51388930895251 : Nat.Prime 51388930895251 :=
  lucas_w 51388930895251 2 3 3 [2, 3, 5, 13, 5270659579] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s13 (pc pr_5270659579 pn)))))

def pr_19137899930059302031474558033 : Nat.Prime 19137899930059302031474558033 :=
  lucas_w 19137899930059302031474558033 5 6 4 [2, 3, 37, 3119, 67230503, 51388930895251] (by decide +kernel) (pc s2 (pc s3 (pc s37 (pc s3119 (pc pr_67230503 (pc pr_51388930895251 pn))))))

def pr_11661547 : Nat.Prime 11661547 :=
  lucas_w 11661547 3 2 1 [2, 3, 13, 47, 3181] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s47 (pc s3181 pn)))))

def pr_140961011 : Nat.Prime 140961011 :=
  lucas_w 140961011 6 2 1 [2, 5, 3187, 4423] (by decide +kernel) (pc s2 (pc s5 (pc s3187 (pc s4423 pn))))

def pr_3777931 : Nat.Prime 3777931 :=
  lucas_w 3777931 3 2 2 [2, 3, 5, 13, 3229] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s13 (pc s3229 pn)))))

def pr_5967000268841 : Nat.Prime 5967000268841 :=
  lucas_w 5967000268841 3 3 3 [2, 5, 13, 29, 31, 3257, 3919] (by decide +kernel) (pc s2 (pc s5 (pc s13 (pc s29 (pc s31 (pc s3257 (pc s3919 pn)))))))

def pr_549154537 : Nat.Prime 549154537 :=
  lucas_w 549154537 5 2 3 [2, 3, 7, 17, 59, 3259] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 (pc s59 (pc s3259 pn))))))

def pr_274577269 : Nat.Prime 274577269 :=
  lucas_w 274577269 2 2 2 [2, 3, 7, 17, 59, 3259] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 (pc s59 (pc s3259 pn))))))

def pr_91177999777 : Nat.Prime 91177999777 :=
  lucas_w 91177999777 11 3 5 [2, 3, 3271, 96787] (by decide +kernel) (pc s2 (pc s3 (pc s3271 (pc s96787 pn))))

def pr_119953 : Nat.Prime 119953 :=
  lucas_w 119953 5 2 4 [2, 3, 7, 17] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s17 pn))))

def pr_479813 : Nat.Prime 479813 :=
  lucas_w 479813 2 2 2 [2, 119953] (by decide +kernel) (pc s2 (pc pr_119953 pn))

def pr_959627 : Nat.Prime 959627 :=
  lucas_w 959627 2 2 1 [2, 479813] (by decide +kernel) (pc s2 (pc pr_479813 pn))

def pr_114671 : Nat.Prime 114671 :=
  lucas_w 114671 13 2 1 [2, 5, 11467] (by decide +kernel) (pc s2 (pc s5 (pc s11467 pn)))

def pr_229343 : Nat.Prime 229343 :=
  lucas_w 229343 5 2 1 [2, 114671] (by decide +kernel) (pc s2 (pc pr_114671 pn))

def pr_4318133 : Nat.Prime 4318133 :=
  lucas_w 4318133 2 2 2 [2, 7, 13, 11863] (by decide +kernel) (pc s2 (pc s7 (pc s13 (pc s11863 pn))))

def pr_29710007298571 : Nat.Prime 29710007298571 :=
  lucas_w 29710007298571 2 3 1 [2, 3, 5, 229343, 4318133] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc pr_229343 (pc pr_4318133 pn)))))

def pr_1627296971552536067311799707 : Nat.Prime 1627296971552536067311799707 :=
  lucas_w 1627296971552536067311799707 5 6 1 [2, 3, 31, 1579, 3299, 56531, 29710007298571] (by decide +kernel) (pc s2 (pc s3 (pc s31 (pc s1579 (pc s3299 (pc s56531 (pc pr_29710007298571 pn)))))))

def pr_620561593 : Nat.Prime 620561593 :=
  lucas_w 620561593 5 2 3 [2, 3, 7, 373, 3301] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s373 (pc s3301 pn)))))

def pr_511171 : Nat.Prime 511171 :=
  lucas_w 511171 13 2 1 [2, 3, 5, 11, 1549] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s11 (pc s1549 pn)))))

def pr_3252209 : Nat.Prime 3252209 :=
  lucas_w 3252209 3 2 4 [2, 181, 1123] (by decide +kernel) (pc s2 (pc s181 (pc s1123 pn)))

def pr_6504419 : Nat.Prime 6504419 :=
  lucas_w 6504419 2 2 1 [2, 3252209] (by decide +kernel) (pc s2 (pc pr_3252209 pn))

def pr_201046303 : Nat.Prime 201046303 :=
  lucas_w 201046303 3 2 2 [2, 3, 467, 23917] (by decide +kernel) (pc s2 (pc s3 (pc s467 (pc s23917 pn))))

def pr_6789896581958401 : Nat.Prime 6789896581958401 :=
  lucas_w 6789896581958401 11 4 8 [2, 3, 5, 1759, 201046303] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1759 (pc pr_201046303 pn)))))

def pr_757657739489239231906051 : Nat.Prime 757657739489239231906051 :=
  lucas_w 757657739489239231906051 10 5 2 [2, 3, 5, 19, 31, 421, 6789896581958401] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s19 (pc s31 (pc s421 (pc pr_6789896581958401 pn)))))))

def pr_2351069684886647866572594278831447569 : Nat.Prime 2351069684886647866572594278831447569 :=
  lucas_w 2351069684886647866572594278831447569 13 8 4 [2, 3, 3313, 6504419, 757657739489239231906051] (by decide +kernel) (pc s2 (pc s3 (pc s3313 (pc pr_6504419 (pc pr_757657739489239231906051 pn)))))

def pr_28058201063 : Nat.Prime 28058201063 :=
  lucas_w 28058201063 5 3 1 [2, 599, 811, 28879] (by decide +kernel) (pc s2 (pc s599 (pc s811 (pc s28879 pn))))

def pr_2995367 : Nat.Prime 2995367 :=
  lucas_w 2995367 5 2 1 [2, 11, 17, 8009] (by decide +kernel) (pc s2 (pc s11 (pc s17 (pc s8009 pn))))

def pr_808749091 : Nat.Prime 808749091 :=
  lucas_w 808749091 10 2 3 [2, 3, 5, 2995367] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc pr_2995367 pn))))

def pr_163333348920179 : Nat.Prime 163333348920179 :=
  lucas_w 163333348920179 2 3 1 [2, 241, 419, 808749091] (by decide +kernel) (pc s2 (pc s241 (pc s419 (pc pr_808749091 pn))))

def pr_4544067373638796486423 : Nat.Prime 4544067373638796486423 :=
  lucas_w 4544067373638796486423 3 5 2 [2, 3, 37, 1129, 163333348920179] (by decide +kernel) (pc s2 (pc s3 (pc s37 (pc s1129 (pc pr_163333348920179 pn)))))

def pr_235106968488664786657259427883144757 : Nat.Prime 235106968488664786657259427883144757 :=
  lucas_w 235106968488664786657259427883144757 2 8 2 [2, 461, 28058201063, 4544067373638796486423] (by decide +kernel) (pc s2 (pc s461 (pc pr_28058201063 (pc pr_4544067373638796486423 pn))))

def pr_430753097 : Nat.Prime 430753097 :=
  lucas_w 430753097 3 2 3 [2, 3319, 16223] (by decide +kernel) (pc s2 (pc s3319 (pc s16223 pn)))

def pr_100291 : Nat.Prime 100291 :=
  lucas_w 100291 3 2 1 [2, 3, 5, 3343] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s3343 pn))))

def pr_314827 : Nat.Prime 314827 :=
  lucas_w 314827 3 2 1 [2, 3, 137, 383] (by decide +kernel) (pc s2 (pc s3 (pc s137 (pc s383 pn))))

def pr_81612772586927 : Nat.Prime 81612772586927 :=
  lucas_w 81612772586927 5 3 1 [2, 7, 3169, 5843, 314827] (by decide +kernel) (pc s2 (pc s7 (pc s3169 (pc s5843 (pc pr_314827 pn)))))

def pr_302647582643914523473 : Nat.Prime 302647582643914523473 :=
  lucas_w 302647582643914523473 5 5 4 [2, 3, 23, 3359, 81612772586927] (by decide +kernel) (pc s2 (pc s3 (pc s23 (pc s3359 (pc pr_81612772586927 pn)))))

def pr_120848459 : Nat.Prime 120848459 :=
  lucas_w 120848459 6 2 1 [2, 103, 173, 3391] (by decide +kernel) (pc s2 (pc s103 (pc s173 (pc s3391 pn))))

def pr_2014141 : Nat.Prime 2014141 :=
  lucas_w 2014141 6 2 2 [2, 3, 5, 33569] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s33569 pn))))

def pr_1191615379 : Nat.Prime 1191615379 :=
  lucas_w 1191615379 10 2 1 [2, 3, 3461, 57383] (by decide +kernel) (pc s2 (pc s3 (pc s3461 (pc s57383 pn))))

def pr_59580769 : Nat.Prime 59580769 :=
  lucas_w 59580769 7 2 5 [2, 3, 13, 47741] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s47741 pn))))

def pr_25639297067 : Nat.Prime 25639297067 :=
  lucas_w 25639297067 5 3 1 [2, 53, 3463, 69847] (by decide +kernel) (pc s2 (pc s53 (pc s3463 (pc s69847 pn))))

def pr_5429323 : Nat.Prime 5429323 :=
  lucas_w 5429323 7 2 3 [2, 3, 29, 3467] (by decide +kernel) (pc s2 (pc s3 (pc s29 (pc s3467 pn))))

def pr_4662337 : Nat.Prime 4662337 :=
  lucas_w 4662337 19 2 6 [2, 3, 7, 3469] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s3469 pn))))

def pr_167953 : Nat.Prime 167953 :=
  lucas_w 167953 5 2 4 [2, 3, 3499] (by decide +kernel) (pc s2 (pc s3 (pc s3499 pn)))

def pr_17165170233179 : Nat.Prime 17165170233179 :=
  lucas_w 17165170233179 2 3 2 [2, 11, 173, 227, 1013, 1783] (by decide +kernel) (pc s2 (pc s11 (pc s173 (pc s227 (pc s1013 (pc s1783 pn))))))

def pr_109860316544349437653 : Nat.Prime 109860316544349437653 :=
  lucas_w 109860316544349437653 2 5 3 [2, 3, 19, 3119, 17165170233179] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s3119 (pc pr_17165170233179 pn)))))

def pr_61820597325836315556096161 : Nat.Prime 61820597325836315556096161 :=
  lucas_w 61820597325836315556096161 3 6 5 [2, 5, 3517, 109860316544349437653] (by decide +kernel) (pc s2 (pc s5 (pc s3517 (pc pr_109860316544349437653 pn))))

def pr_79512691 : Nat.Prime 79512691 :=
  lucas_w 79512691 2 2 1 [2, 3, 5, 1291, 2053] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s1291 (pc s2053 pn)))))

def pr_6734406876937 : Nat.Prime 6734406876937 :=
  lucas_w 6734406876937 5 3 3 [2, 3, 3529, 79512691] (by decide +kernel) (pc s2 (pc s3 (pc s3529 (pc pr_79512691 pn))))

def pr_63064619 : Nat.Prime 63064619 :=
  lucas_w 63064619 2 2 1 [2, 29, 499, 2179] (by decide +kernel) (pc s2 (pc s29 (pc s499 (pc s2179 pn))))

def pr_105751 : Nat.Prime 105751 :=
  lucas_w 105751 7 2 3 [2, 3, 5, 47] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s47 pn))))

def pr_8037077 : Nat.Prime 8037077 :=
  lucas_w 8037077 2 2 2 [2, 19, 105751] (by decide +kernel) (pc s2 (pc s19 (pc pr_105751 pn)))

def pr_884078471 : Nat.Prime 884078471 :=
  lucas_w 884078471 19 2 1 [2, 5, 11, 8037077] (by decide +kernel) (pc s2 (pc s5 (pc s11 (pc pr_8037077 pn))))

def pr_10608941653 : Nat.Prime 10608941653 :=
  lucas_w 10608941653 2 3 2 [2, 3, 884078471] (by decide +kernel) (pc s2 (pc s3 (pc pr_884078471 pn)))

def pr_127307299837 : Nat.Prime 127307299837 :=
  lucas_w 127307299837 5 3 2 [2, 3, 10608941653] (by decide +kernel) (pc s2 (pc s3 (pc pr_10608941653 pn)))

def pr_188414803758761 : Nat.Prime 188414803758761 :=
  lucas_w 188414803758761 3 3 3 [2, 5, 37, 127307299837] (by decide +kernel) (pc s2 (pc s5 (pc s37 (pc pr_127307299837 pn))))

def pr_288651479358421853 : Nat.Prime 288651479358421853 :=
  lucas_w 288651479358421853 2 4 2 [2, 383, 188414803758761] (by decide +kernel) (pc s2 (pc s383 (pc pr_188414803758761 pn)))

def pr_400452613505337677439783420844969 : Nat.Prime 400452613505337677439783420844969 :=
  lucas_w 400452613505337677439783420844969 13 7 3 [2, 3, 7, 37, 3539, 63064619, 288651479358421853] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s37 (pc s3539 (pc pr_63064619 (pc pr_288651479358421853 pn)))))))

def pr_167174915857 : Nat.Prime 167174915857 :=
  lucas_w 167174915857 5 3 4 [2, 3, 13, 3541, 75659] (by decide +kernel) (pc s2 (pc s3 (pc s13 (pc s3541 (pc s75659 pn)))))

def pr_468954881 : Nat.Prime 468954881 :=
  lucas_w 468954881 3 2 8 [2, 5, 103, 3557] (by decide +kernel) (pc s2 (pc s5 (pc s103 (pc s3557 pn))))

def pr_13923556536966049 : Nat.Prime 13923556536966049 :=
  lucas_w 13923556536966049 11 4 5 [2, 3, 7, 431, 523, 3559, 8609] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s431 (pc s523 (pc s3559 (pc s8609 pn)))))))

def pr_1074345998723 : Nat.Prime 1074345998723 :=
  lucas_w 1074345998723 5 3 1 [2, 1861, 3571, 80831] (by decide +kernel) (pc s2 (pc s1861 (pc s3571 (pc s80831 pn))))

def pr_173137 : Nat.Prime 173137 :=
  lucas_w 173137 5 2 4 [2, 3, 3607] (by decide +kernel) (pc s2 (pc s3 (pc s3607 pn)))

def pr_758731 : Nat.Prime 758731 :=
  lucas_w 758731 7 2 1 [2, 3, 5, 7, 3613] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s7 (pc s3613 pn)))))

def pr_173617 : Nat.Prime 173617 :=
  lucas_w 173617 5 2 4 [2, 3, 3617] (by decide +kernel) (pc s2 (pc s3 (pc s3617 pn)))

def pr_240043 : Nat.Prime 240043 :=
  lucas_w 240043 3 2 1 [2, 3, 11, 3637] (by decide +kernel) (pc s2 (pc s3 (pc s11 (pc s3637 pn))))

def pr_274804273 : Nat.Prime 274804273 :=
  lucas_w 274804273 5 2 4 [2, 3, 173, 3677] (by decide +kernel) (pc s2 (pc s3 (pc s173 (pc s3677 pn))))

def pr_59154019 : Nat.Prime 59154019 :=
  lucas_w 59154019 7 2 1 [2, 3, 7, 11, 61, 2099] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s11 (pc s61 (pc s2099 pn))))))

def pr_195511012969243 : Nat.Prime 195511012969243 :=
  lucas_w 195511012969243 3 3 1 [2, 3, 149, 3697, 59154019] (by decide +kernel) (pc s2 (pc s3 (pc s149 (pc s3697 (pc pr_59154019 pn)))))

def pr_30073060607559451 : Nat.Prime 30073060607559451 :=
  lucas_w 30073060607559451 11 4 2 [2, 3, 5, 13, 59, 661, 1811, 3701] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s13 (pc s59 (pc s661 (pc s1811 (pc s3701 pn))))))))

def pr_86541131 : Nat.Prime 86541131 :=
  lucas_w 86541131 6 2 1 [2, 5, 13, 179, 3719] (by decide +kernel) (pc s2 (pc s5 (pc s13 (pc s179 (pc s3719 pn)))))

def pr_7211761 : Nat.Prime 7211761 :=
  lucas_w 7211761 22 2 4 [2, 3, 5, 151, 199] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s151 (pc s199 pn)))))

def pr_3605881 : Nat.Prime 3605881 :=
  lucas_w 3605881 13 2 3 [2, 3, 5, 151, 199] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s151 (pc s199 pn)))))

def pr_425563 : Nat.Prime 425563 :=
  lucas_w 425563 3 2 1 [2, 3, 19, 3733] (by decide +kernel) (pc s2 (pc s3 (pc s19 (pc s3733 pn))))

def pr_106391 : Nat.Prime 106391 :=
  lucas_w 106391 23 2 1 [2, 5, 10639] (by decide +kernel) (pc s2 (pc s5 (pc s10639 pn)))

def pr_648019 : Nat.Prime 648019 :=
  lucas_w 648019 2 2 2 [2, 3, 7, 37, 139] (by decide +kernel) (pc s2 (pc s3 (pc s7 (pc s37 (pc s139 pn)))))

def pr_5423360634619777 : Nat.Prime 5423360634619777 :=
  lucas_w 5423360634619777 5 4 7 [2, 3, 29, 67, 3739, 648019] (by decide +kernel) (pc s2 (pc s3 (pc s29 (pc s67 (pc s3739 (pc pr_648019 pn))))))

def pr_217517 : Nat.Prime 217517 :=
  lucas_w 217517 3 2 2 [2, 13, 47, 89] (by decide +kernel) (pc s2 (pc s13 (pc s47 (pc s89 pn))))

def pr_2463619 : Nat.Prime 2463619 :=
  lucas_w 2463619 3 2 1 [2, 3, 109, 3767] (by decide +kernel) (pc s2 (pc s3 (pc s109 (pc s3767 pn))))

def pr_68588851 : Nat.Prime 68588851 :=
  lucas_w 68588851 10 2 2 [2, 3, 5, 11, 3779] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s11 (pc s3779 pn)))))

def pr_745531 : Nat.Prime 745531 :=
  lucas_w 745531 2 2 1 [2, 3, 5, 24851] (by decide +kernel) (pc s2 (pc s3 (pc s5 (pc s24851 pn))))

def pr_4038525418843 : Nat.Prime 4038525418843 :=
  lucas_w 4038525418843 5 3 2 [2, 3, 71, 431, 1933, 3793] (by decide +kernel) (pc s2 (pc s3 (pc s71 (pc s431 (pc s1933 (pc s3793 pn))))))

-- Section 3. The 212 classes: a is no odd multiple of 3 q (one theorem k<3q> per class).

-- The balance equation of the step, for the set P of simple odd primes.
def Bal (m : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p

theorem bal_mk {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) : Bal m P :=
  And.intro hP E

-- The consequences of the balance equation used below (from the lemma facts of the parent file):
-- bT1 (a prime of p + 1 is simple), bT2 (a prime of 2^m + 1 is simple), bT3 (no prime has two sources p, p'),
-- bT4 (no prime divides 2^m + 1 and some p + 1), bT6 (no square divides p + 1), bT8 (no prime divides 3^11 + 1
-- and some p + 1), and the base chain 67, 661, 17, 331, 83, 7.
theorem base {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    (∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∈ P) ∧
    (∀ c D : ℕ, c.Prime → (c ≠ 2 ∧ c ≠ 3) → c ∣ 2 ^ D + 1 → 2 ^ D + 1 ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c p p' : ℕ, c.Prime → p ∈ P → p' ∈ P →
      (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1 ∧ c ∣ p' + 1 ∧ p ≠ p') → False) ∧
    (∀ c D p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∣ 2 ^ D + 1 →
      2 ^ D + 1 ∣ 2 ^ m + 1 → False) ∧
    (∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c * c ∣ p + 1) → False) ∧
    (∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ 1 + 3 ^ 11 ∧ c ∣ p + 1) → False) ∧
    67 ∈ P ∧ 661 ∈ P ∧ 17 ∈ P ∧ 331 ∈ P ∧ 83 ∈ P ∧ 7 ∈ P := by
  have hP := And.left B
  have E := And.right B
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, S7, S8⟩ := facts hP hK E
  have T1 : ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∈ P :=
    fun c p hc hp h => S1 c hc h.1 (hnz h.2.1) p hp h.2.2
  have T2 : ∀ c D : ℕ, c.Prime → (c ≠ 2 ∧ c ≠ 3) → c ∣ 2 ^ D + 1 → 2 ^ D + 1 ∣ 2 ^ m + 1 → c ∈ P :=
    fun c D hc h hq hd => S2 c hc h.1 (hnz h.2) (hq.trans hd)
  have T3 : ∀ c p p' : ℕ, c.Prime → p ∈ P → p' ∈ P →
      (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1 ∧ c ∣ p' + 1 ∧ p ≠ p') → False :=
    fun c p p' hc hp hp' h => h.2.2.2.2 (S3 c hc h.1 (hnz h.2.1) p hp p' hp' h.2.2.1 h.2.2.2.1)
  have T4 : ∀ c D p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∣ 2 ^ D + 1 →
      2 ^ D + 1 ∣ 2 ^ m + 1 → False :=
    fun c D p hc hp h hq hd => S4 c hc h.1 (hnz h.2.1) (hq.trans hd) p hp h.2.2
  have T6 : ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c * c ∣ p + 1) → False :=
    fun c p hc hp h => S6 c hc h.1 (hnz h.2.1) p hp h.2.2
  have T8 : ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ 1 + 3 ^ 11 ∧ c ∣ p + 1) → False :=
    fun c p hc hp h => S8 c hc h.1 (hnz h.2.1) h.2.2.1 p hp h.2.2.2
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 := T1 17 67 (by norm_num) g67 (by norm_num)
  have g331 := T1 331 661 (by norm_num) g661 (by norm_num)
  have g83 := T1 83 331 (by norm_num) g331 (by norm_num)
  have g7 := T1 7 83 (by norm_num) g83 (by norm_num)
  exact ⟨T1, T2, T3, T4, T6, T8, g67, g661, g17, g331, g83, g7⟩

theorem bT1 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∈ P := (base B).1
theorem bT2 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c D : ℕ, c.Prime → (c ≠ 2 ∧ c ≠ 3) → c ∣ 2 ^ D + 1 → 2 ^ D + 1 ∣ 2 ^ m + 1 → c ∈ P := (base B).2.1
theorem bT3 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c p p' : ℕ, c.Prime → p ∈ P → p' ∈ P →
      (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1 ∧ c ∣ p' + 1 ∧ p ≠ p') → False := (base B).2.2.1
theorem bT4 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c D p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p + 1) → c ∣ 2 ^ D + 1 →
      2 ^ D + 1 ∣ 2 ^ m + 1 → False := (base B).2.2.2.1
theorem bT6 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c * c ∣ p + 1) → False := (base B).2.2.2.2.1
theorem bT8 {m : ℕ} {P : Finset ℕ} (B : Bal m P) :
    ∀ c p : ℕ, c.Prime → p ∈ P → (c ≠ 2 ∧ c ≠ 3 ∧ c ∣ 1 + 3 ^ 11 ∧ c ∣ p + 1) → False := (base B).2.2.2.2.2.1
theorem bg67 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 67 ∈ P := (base B).2.2.2.2.2.2.1
theorem bg661 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 661 ∈ P := (base B).2.2.2.2.2.2.2.1
theorem bg17 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 17 ∈ P := (base B).2.2.2.2.2.2.2.2.1
theorem bg331 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 331 ∈ P := (base B).2.2.2.2.2.2.2.2.2.1
theorem bg83 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 83 ∈ P := (base B).2.2.2.2.2.2.2.2.2.2.1
theorem bg7 {m : ℕ} {P : Finset ℕ} (B : Bal m P) : 7 ∈ P := (base B).2.2.2.2.2.2.2.2.2.2.2

theorem k409 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 409)) = 3 * 409) : False := by  -- q = 409: 5^2 divides 2422099+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g2422099 := bT2 B 2422099 (3 * 409) pr_2422099 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 2422099 s5 g2422099 (by decide +kernel)

theorem k503 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 503)) = 3 * 503) : False := by  -- q = 503: 5 divides 3019+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g3019 := bT2 B 3019 (3 * 503) s3019 (by decide +kernel) (by decide +kernel) hd
  have g151 := bT1 B 151 3019 s151 g3019 (by decide +kernel)
  have g19 := bT1 B 19 151 s19 g151 (by decide +kernel)
  exact bT3 B 5 3019 19 s5 g3019 g19 (by decide +kernel)

theorem k613 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 613)) = 3 * 613) : False := by  -- q = 613: 7 divides 14713+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g14713 := bT2 B 14713 (3 * 613) s14713 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 14713 83 s7 g14713 (bg83 B) (by decide +kernel)

theorem k619 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 619)) = 3 * 619) : False := by  -- q = 619: 5^2 divides 14449+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g2109553 := bT2 B 2109553 (3 * 619) pr_2109553 (by decide +kernel) (by decide +kernel) hd
  have g14449 := bT1 B 14449 2109553 s14449 g2109553 (by decide +kernel)
  exact bT6 B 5 14449 s5 g14449 (by decide +kernel)

theorem k701 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 701)) = 3 * 701) : False := by  -- q = 701: 7 divides 214507+1 and 41+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g214507 := bT2 B 214507 (3 * 701) pr_214507 (by decide +kernel) (by decide +kernel) hd
  have g163 := bT1 B 163 214507 s163 g214507 (by decide +kernel)
  have g41 := bT1 B 41 163 s41 g163 (by decide +kernel)
  exact bT3 B 7 214507 41 s7 g214507 g41 (by decide +kernel)

theorem k739 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 739)) = 3 * 739) : False := by  -- q = 739: 5^2 divides 2699+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g124153 := bT2 B 124153 (3 * 739) pr_124153 (by decide +kernel) (by decide +kernel) hd
  have g2699 := bT1 B 2699 124153 s2699 g124153 (by decide +kernel)
  exact bT6 B 5 2699 s5 g2699 (by decide +kernel)

theorem k811 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 811)) = 3 * 811) : False := by  -- q = 811: 7 divides 503+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1145597046576907 (3 * 811) pr_1145597046576907 (by decide +kernel) (by decide +kernel) hd
  have g503 := bT1 B 503 1145597046576907 s503 gB0 (by decide +kernel)
  exact bT3 B 7 503 83 s7 g503 (bg83 B) (by decide +kernel)

theorem k827 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 827)) = 3 * 827) : False := by  -- q = 827: 5 divides P56+1 and 56988439+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 69787377067722881486602094502761253930262932578924438539 (3 * 827) pr_69787377067722881486602094502761253930262932578924438539 (by decide +kernel) (by decide +kernel) hd
  have g56988439 := bT1 B 56988439 69787377067722881486602094502761253930262932578924438539 pr_56988439 gB0 (by decide +kernel)
  exact bT3 B 5 69787377067722881486602094502761253930262932578924438539 56988439 s5 gB0 g56988439 (by decide +kernel)

theorem k863 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 863)) = 3 * 863) : False := by  -- q = 863: 5 divides 5179+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g5179 := bT2 B 5179 (3 * 863) s5179 (by decide +kernel) (by decide +kernel) hd
  have g37 := bT1 B 37 5179 s37 g5179 (by decide +kernel)
  have g19 := bT1 B 19 37 s19 g37 (by decide +kernel)
  exact bT3 B 5 5179 19 s5 g5179 g19 (by decide +kernel)

theorem k953 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 953)) = 3 * 953) : False := by  -- q = 953: 17 divides 67+1 and 790250473+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g790250473 := bT2 B 790250473 (3 * 953) pr_790250473 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 790250473 s17 (bg67 B) g790250473 (by decide +kernel)

theorem k1019 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1019)) = 3 * 1019) : False := by  -- q = 1019: 11^2 divides P13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 3085211952481 (3 * 1019) pr_3085211952481 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 11 3085211952481 s11 gB0 (by decide +kernel)

theorem k1031 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1031)) = 3 * 1031) : False := by  -- q = 1031: 17 divides 67+1 and 2447+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g773251 := bT2 B 773251 (3 * 1031) pr_773251 (by decide +kernel) (by decide +kernel) hd
  have g2447 := bT1 B 2447 773251 s2447 g773251 (by decide +kernel)
  exact bT3 B 17 67 2447 s17 (bg67 B) g2447 (by decide +kernel)

theorem k1033 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1033)) = 3 * 1033) : False := by  -- q = 1033: 89^2 divides 586153+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 24651922299337 (3 * 1033) pr_24651922299337 (by decide +kernel) (by decide +kernel) hd
  have g586153 := bT1 B 586153 24651922299337 pr_586153 gB0 (by decide +kernel)
  exact bT6 B 89 586153 s89 g586153 (by decide +kernel)

theorem k1051 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1051)) = 3 * 1051) : False := by  -- q = 1051: 7 divides 83+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 26015176530521 (3 * 1051) pr_26015176530521 (by decide +kernel) (by decide +kernel) hd
  have g2131 := bT1 B 2131 26015176530521 s2131 gB0 (by decide +kernel)
  have g13 := bT1 B 13 2131 s13 g2131 (by decide +kernel)
  exact bT3 B 7 83 13 s7 (bg83 B) g13 (by decide +kernel)

theorem k1061 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1061)) = 3 * 1061) : False := by  -- q = 1061: 7^2 divides 97+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2067568579 (3 * 1061) pr_2067568579 (by decide +kernel) (by decide +kernel) hd
  have g97 := bT1 B 97 2067568579 s97 gB0 (by decide +kernel)
  exact bT6 B 7 97 s7 g97 (by decide +kernel)

theorem k1063 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1063)) = 3 * 1063) : False := by  -- q = 1063: 5 divides 6379+1 and 29+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g6379 := bT2 B 6379 (3 * 1063) s6379 (by decide +kernel) (by decide +kernel) hd
  have g29 := bT1 B 29 6379 s29 g6379 (by decide +kernel)
  exact bT3 B 5 6379 29 s5 g6379 g29 (by decide +kernel)

theorem k1069 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1069)) = 3 * 1069) : False := by  -- q = 1069: 5^2 divides 64826299+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g64826299 := bT2 B 64826299 (3 * 1069) pr_64826299 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 64826299 s5 g64826299 (by decide +kernel)

theorem k1087 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1087)) = 3 * 1087) : False := by  -- q = 1087: 17 divides 67+1 and 1801+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 11984592409 (3 * 1087) pr_11984592409 (by decide +kernel) (by decide +kernel) hd
  have g1801 := bT1 B 1801 11984592409 s1801 gB0 (by decide +kernel)
  exact bT3 B 17 67 1801 s17 (bg67 B) g1801 (by decide +kernel)

theorem k1091 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1091)) = 3 * 1091) : False := by  -- q = 1091: 7 divides 1637+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g6547 := bT2 B 6547 (3 * 1091) s6547 (by decide +kernel) (by decide +kernel) hd
  have g1637 := bT1 B 1637 6547 s1637 g6547 (by decide +kernel)
  have g13 := bT1 B 13 1637 s13 g1637 (by decide +kernel)
  exact bT3 B 7 1637 13 s7 g1637 g13 (by decide +kernel)

theorem k1117 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1117)) = 3 * 1117) : False := by  -- q = 1117: 17 divides 67+1 and 191918473+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g191918473 := bT2 B 191918473 (3 * 1117) pr_191918473 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 191918473 s17 (bg67 B) g191918473 (by decide +kernel)

theorem k1123 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1123)) = 3 * 1123) : False := by  -- q = 1123: 7^2 divides 293+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g26953 := bT2 B 26953 (3 * 1123) s26953 (by decide +kernel) (by decide +kernel) hd
  have g13477 := bT1 B 13477 26953 s13477 g26953 (by decide +kernel)
  have g293 := bT1 B 293 13477 s293 g13477 (by decide +kernel)
  exact bT6 B 7 293 s7 g293 (by decide +kernel)

theorem k1129 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1129)) = 3 * 1129) : False := by  -- q = 1129: 7 divides 83+1 and 3863+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 5297035427 (3 * 1129) pr_5297035427 (by decide +kernel) (by decide +kernel) hd
  have g15451 := bT1 B 15451 5297035427 s15451 gB0 (by decide +kernel)
  have g3863 := bT1 B 3863 15451 s3863 g15451 (by decide +kernel)
  exact bT3 B 7 83 3863 s7 (bg83 B) g3863 (by decide +kernel)

theorem k1187 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1187)) = 3 * 1187) : False := by  -- q = 1187: 5^2 divides 115262449+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g115262449 := bT2 B 115262449 (3 * 1187) pr_115262449 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 115262449 s5 g115262449 (by decide +kernel)

theorem k1201 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1201)) = 3 * 1201) : False := by  -- q = 1201: 67 divides 3^11+1 and 2983620281+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2983620281 (3 * 1201) pr_2983620281 (by decide +kernel) (by decide +kernel) hd
  exact bT8 B 67 2983620281 s67 gB0 (by decide +kernel)

theorem k1213 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1213)) = 3 * 1213) : False := by  -- q = 1213: 5 divides 719+1 and 52709+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 3777892251034479160417 (3 * 1213) pr_3777892251034479160417 (by decide +kernel) (by decide +kernel) hd
  have g719 := bT1 B 719 3777892251034479160417 s719 gB0 (by decide +kernel)
  have g52709 := bT1 B 52709 3777892251034479160417 s52709 gB0 (by decide +kernel)
  exact bT3 B 5 719 52709 s5 g719 g52709 (by decide +kernel)

theorem k1217 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1217)) = 3 * 1217) : False := by  -- q = 1217: 7 divides 503+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g407042689 := bT2 B 407042689 (3 * 1217) pr_407042689 (by decide +kernel) (by decide +kernel) hd
  have g503 := bT1 B 503 407042689 s503 g407042689 (by decide +kernel)
  exact bT3 B 7 503 83 s7 g503 (bg83 B) (by decide +kernel)

theorem k1231 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1231)) = 3 * 1231) : False := by  -- q = 1231: 7 divides 19649950753+1 and 8939923+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 19649950753 (3 * 1231) pr_19649950753 (by decide +kernel) (by decide +kernel) hd
  have g8939923 := bT1 B 8939923 19649950753 pr_8939923 gB0 (by decide +kernel)
  exact bT3 B 7 19649950753 8939923 s7 gB0 g8939923 (by decide +kernel)

theorem k1259 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1259)) = 3 * 1259) : False := by  -- q = 1259: 5 divides 3389+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1928747713 (3 * 1259) pr_1928747713 (by decide +kernel) (by decide +kernel) hd
  have g20333 := bT1 B 20333 1928747713 s20333 gB0 (by decide +kernel)
  have g3389 := bT1 B 3389 20333 s3389 g20333 (by decide +kernel)
  have g113 := bT1 B 113 3389 s113 g3389 (by decide +kernel)
  have g19 := bT1 B 19 113 s19 g113 (by decide +kernel)
  exact bT3 B 5 3389 19 s5 g3389 g19 (by decide +kernel)

theorem k1291 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1291)) = 3 * 1291) : False := by  -- q = 1291: 5 divides P17+1 and 57829+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 16981242584548819 (3 * 1291) pr_16981242584548819 (by decide +kernel) (by decide +kernel) hd
  have g24982127 := bT1 B 24982127 16981242584548819 pr_24982127 gB0 (by decide +kernel)
  have g57829 := bT1 B 57829 24982127 s57829 g24982127 (by decide +kernel)
  exact bT3 B 5 16981242584548819 57829 s5 gB0 g57829 (by decide +kernel)

theorem k1297 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1297)) = 3 * 1297) : False := by  -- q = 1297: 17 divides 67+1 and 101+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2047008409 (3 * 1297) pr_2047008409 (by decide +kernel) (by decide +kernel) hd
  have g101 := bT1 B 101 2047008409 s101 gB0 (by decide +kernel)
  exact bT3 B 17 67 101 s17 (bg67 B) g101 (by decide +kernel)

theorem k1301 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1301)) = 3 * 1301) : False := by  -- q = 1301: 5^2 divides 35970049+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g35970049 := bT2 B 35970049 (3 * 1301) pr_35970049 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 35970049 s5 g35970049 (by decide +kernel)

theorem k1303 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1303)) = 3 * 1303) : False := by  -- q = 1303: 5 divides 29+1 and 79+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g111304867 := bT2 B 111304867 (3 * 1303) pr_111304867 (by decide +kernel) (by decide +kernel) hd
  have g145687 := bT1 B 145687 111304867 pr_145687 g111304867 (by decide +kernel)
  have g18211 := bT1 B 18211 145687 s18211 g145687 (by decide +kernel)
  have g29 := bT1 B 29 18211 s29 g18211 (by decide +kernel)
  have g157 := bT1 B 157 18211 s157 g18211 (by decide +kernel)
  have g79 := bT1 B 79 157 s79 g157 (by decide +kernel)
  exact bT3 B 5 29 79 s5 g29 g79 (by decide +kernel)

theorem k1321 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1321)) = 3 * 1321) : False := by  -- q = 1321: 7 divides 307+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g87187 := bT2 B 87187 (3 * 1321) s87187 (by decide +kernel) (by decide +kernel) hd
  have g307 := bT1 B 307 87187 s307 g87187 (by decide +kernel)
  exact bT3 B 7 307 83 s7 g307 (bg83 B) (by decide +kernel)

theorem k1373 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1373)) = 3 * 1373) : False := by  -- q = 1373: 13^2 divides 18118151+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 810098767097 (3 * 1373) pr_810098767097 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 1956760307 810098767097 pr_1956760307 gB0 (by decide +kernel)
  have g18118151 := bT1 B 18118151 1956760307 pr_18118151 gB1 (by decide +kernel)
  exact bT6 B 13 18118151 s13 g18118151 (by decide +kernel)

theorem k1381 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1381)) = 3 * 1381) : False := by  -- q = 1381: 5^2 divides 563449+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1126897 := bT2 B 1126897 (3 * 1381) pr_1126897 (by decide +kernel) (by decide +kernel) hd
  have g563449 := bT1 B 563449 1126897 pr_563449 g1126897 (by decide +kernel)
  exact bT6 B 5 563449 s5 g563449 (by decide +kernel)

theorem k1409 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1409)) = 3 * 1409) : False := by  -- q = 1409: 7 divides 83+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 86936317917961 (3 * 1409) pr_86936317917961 (by decide +kernel) (by decide +kernel) hd
  have g617 := bT1 B 617 86936317917961 s617 gB0 (by decide +kernel)
  have g103 := bT1 B 103 617 s103 g617 (by decide +kernel)
  have g13 := bT1 B 13 103 s13 g103 (by decide +kernel)
  exact bT3 B 7 83 13 s7 (bg83 B) g13 (by decide +kernel)

theorem k1429 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1429)) = 3 * 1429) : False := by  -- q = 1429: 5 divides 179+1 and 479+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g171481 := bT2 B 171481 (3 * 1429) pr_171481 (by decide +kernel) (by decide +kernel) hd
  have g179 := bT1 B 179 171481 s179 g171481 (by decide +kernel)
  have g479 := bT1 B 479 171481 s479 g171481 (by decide +kernel)
  exact bT3 B 5 179 479 s5 g179 g479 (by decide +kernel)

theorem k1433 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1433)) = 3 * 1433) : False := by  -- q = 1433: 43 divides 53986843+1 and 1117+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g53986843 := bT2 B 53986843 (3 * 1433) pr_53986843 (by decide +kernel) (by decide +kernel) hd
  have g1117 := bT1 B 1117 53986843 s1117 g53986843 (by decide +kernel)
  exact bT3 B 43 53986843 1117 s43 g53986843 g1117 (by decide +kernel)

theorem k1447 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1447)) = 3 * 1447) : False := by  -- q = 1447: 67 divides 3^11+1 and 10853+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g43411 := bT2 B 43411 (3 * 1447) s43411 (by decide +kernel) (by decide +kernel) hd
  have g10853 := bT1 B 10853 43411 s10853 g43411 (by decide +kernel)
  exact bT8 B 67 10853 s67 g10853 (by decide +kernel)

theorem k1453 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1453)) = 3 * 1453) : False := by  -- q = 1453: 7^2 divides 1567+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g52447489 := bT2 B 52447489 (3 * 1453) pr_52447489 (by decide +kernel) (by decide +kernel) hd
  have g1567 := bT1 B 1567 52447489 s1567 g52447489 (by decide +kernel)
  exact bT6 B 7 1567 s7 g1567 (by decide +kernel)

theorem k1459 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1459)) = 3 * 1459) : False := by  -- q = 1459: 5^2 divides P14+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 53103486016849 (3 * 1459) pr_53103486016849 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 53103486016849 s5 gB0 (by decide +kernel)

theorem k1471 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1471)) = 3 * 1471) : False := by  -- q = 1471: 5 divides 12603529+1 and 11779+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g12603529 := bT2 B 12603529 (3 * 1471) pr_12603529 (by decide +kernel) (by decide +kernel) hd
  have g11779 := bT1 B 11779 12603529 s11779 g12603529 (by decide +kernel)
  exact bT3 B 5 12603529 11779 s5 g12603529 g11779 (by decide +kernel)

theorem k1489 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1489)) = 3 * 1489) : False := by  -- q = 1489: 7 divides 178681+1 and 3191+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g178681 := bT2 B 178681 (3 * 1489) pr_178681 (by decide +kernel) (by decide +kernel) hd
  have g12763 := bT1 B 12763 178681 s12763 g178681 (by decide +kernel)
  have g3191 := bT1 B 3191 12763 s3191 g12763 (by decide +kernel)
  exact bT3 B 7 178681 3191 s7 g178681 g3191 (by decide +kernel)

theorem k1531 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1531)) = 3 * 1531) : False := by  -- q = 1531: 31 divides 24260227+1 and 557+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g24260227 := bT2 B 24260227 (3 * 1531) pr_24260227 (by decide +kernel) (by decide +kernel) hd
  have gB0 := bT2 B 48540167454263713 (3 * 1531) pr_48540167454263713 (by decide +kernel) (by decide +kernel) hd
  have g13367 := bT1 B 13367 48540167454263713 s13367 gB0 (by decide +kernel)
  have g557 := bT1 B 557 13367 s557 g13367 (by decide +kernel)
  exact bT3 B 31 24260227 557 s31 g24260227 g557 (by decide +kernel)

theorem k1543 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1543)) = 3 * 1543) : False := by  -- q = 1543: 5 divides 45512329+1 and 24469+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g45512329 := bT2 B 45512329 (3 * 1543) pr_45512329 (by decide +kernel) (by decide +kernel) hd
  have g4551233 := bT1 B 4551233 45512329 pr_4551233 g45512329 (by decide +kernel)
  have g24469 := bT1 B 24469 4551233 s24469 g4551233 (by decide +kernel)
  exact bT3 B 5 45512329 24469 s5 g45512329 g24469 (by decide +kernel)

theorem k1549 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1549)) = 3 * 1549) : False := by  -- q = 1549: 83 divides 331+1 and 6971+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g27883 := bT2 B 27883 (3 * 1549) s27883 (by decide +kernel) (by decide +kernel) hd
  have g6971 := bT1 B 6971 27883 s6971 g27883 (by decide +kernel)
  exact bT3 B 83 331 6971 s83 (bg331 B) g6971 (by decide +kernel)

theorem k1553 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1553)) = 3 * 1553) : False := by  -- q = 1553: 7 divides 83+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g37273 := bT2 B 37273 (3 * 1553) s37273 (by decide +kernel) (by decide +kernel) hd
  have g18637 := bT1 B 18637 37273 s18637 g37273 (by decide +kernel)
  have g9319 := bT1 B 9319 18637 s9319 g18637 (by decide +kernel)
  have g233 := bT1 B 233 9319 s233 g9319 (by decide +kernel)
  have g13 := bT1 B 13 233 s13 g233 (by decide +kernel)
  exact bT3 B 7 83 13 s7 (bg83 B) g13 (by decide +kernel)

theorem k1583 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1583)) = 3 * 1583) : False := by  -- q = 1583: 11^2 divides 37993+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g37993 := bT2 B 37993 (3 * 1583) s37993 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 11 37993 s11 g37993 (by decide +kernel)

theorem k1597 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1597)) = 3 * 1597) : False := by  -- q = 1597: 7 divides 83+1 and 41+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g268297 := bT2 B 268297 (3 * 1597) pr_268297 (by decide +kernel) (by decide +kernel) hd
  have g163 := bT1 B 163 268297 s163 g268297 (by decide +kernel)
  have g41 := bT1 B 41 163 s41 g163 (by decide +kernel)
  exact bT3 B 7 83 41 s7 (bg83 B) g41 (by decide +kernel)

theorem k1601 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1601)) = 3 * 1601) : False := by  -- q = 1601: 7 divides 3957673+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g3957673 := bT2 B 3957673 (3 * 1601) pr_3957673 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 3957673 83 s7 g3957673 (bg83 B) (by decide +kernel)

theorem k1607 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1607)) = 3 * 1607) : False := by  -- q = 1607: 67 divides 3^11+1 and 2411+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g9643 := bT2 B 9643 (3 * 1607) s9643 (by decide +kernel) (by decide +kernel) hd
  have g2411 := bT1 B 2411 9643 s2411 g9643 (by decide +kernel)
  exact bT8 B 67 2411 s67 g2411 (by decide +kernel)

theorem k1619 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1619)) = 3 * 1619) : False := by  -- q = 1619: 7 divides 1721+1 and 41+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1409134715929 (3 * 1619) pr_1409134715929 (by decide +kernel) (by decide +kernel) hd
  have g1721 := bT1 B 1721 1409134715929 s1721 gB0 (by decide +kernel)
  have g41 := bT1 B 41 1721 s41 g1721 (by decide +kernel)
  exact bT3 B 7 1721 41 s7 g1721 g41 (by decide +kernel)

theorem k1637 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1637)) = 3 * 1637) : False := by  -- q = 1637: 5 divides 4705669+1 and 229+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 49666564149465937 (3 * 1637) pr_49666564149465937 (by decide +kernel) (by decide +kernel) hd
  have g4705669 := bT1 B 4705669 49666564149465937 pr_4705669 gB0 (by decide +kernel)
  have g1831 := bT1 B 1831 4705669 s1831 g4705669 (by decide +kernel)
  have g229 := bT1 B 229 1831 s229 g1831 (by decide +kernel)
  exact bT3 B 5 4705669 229 s5 g4705669 g229 (by decide +kernel)

theorem k1657 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1657)) = 3 * 1657) : False := by  -- q = 1657: 7^2 divides 97+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g39769 := bT2 B 39769 (3 * 1657) s39769 (by decide +kernel) (by decide +kernel) hd
  have g97 := bT1 B 97 39769 s97 g39769 (by decide +kernel)
  exact bT6 B 7 97 s7 g97 (by decide +kernel)

theorem k1663 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1663)) = 3 * 1663) : False := by  -- q = 1663: 17 divides 67+1 and 101+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g43863289 := bT2 B 43863289 (3 * 1663) pr_43863289 (by decide +kernel) (by decide +kernel) hd
  have g101 := bT1 B 101 43863289 s101 g43863289 (by decide +kernel)
  exact bT3 B 17 67 101 s17 (bg67 B) g101 (by decide +kernel)

theorem k1693 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1693)) = 3 * 1693) : False := by  -- q = 1693: 19 divides 151+1 and 61673+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 10728138067 (3 * 1693) pr_10728138067 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 2682034517 10728138067 pr_2682034517 gB0 (by decide +kernel)
  have g151 := bT1 B 151 2682034517 s151 gB1 (by decide +kernel)
  have g2960303 := bT1 B 2960303 2682034517 pr_2960303 gB1 (by decide +kernel)
  have g61673 := bT1 B 61673 2960303 s61673 g2960303 (by decide +kernel)
  exact bT3 B 19 151 61673 s19 g151 g61673 (by decide +kernel)

theorem k1697 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1697)) = 3 * 1697) : False := by  -- q = 1697: 11 divides 1249841+1 and 109+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g4999363 := bT2 B 4999363 (3 * 1697) pr_4999363 (by decide +kernel) (by decide +kernel) hd
  have g1249841 := bT1 B 1249841 4999363 pr_1249841 g4999363 (by decide +kernel)
  have g653 := bT1 B 653 1249841 s653 g1249841 (by decide +kernel)
  have g109 := bT1 B 109 653 s109 g653 (by decide +kernel)
  exact bT3 B 11 1249841 109 s11 g1249841 g109 (by decide +kernel)

theorem k1709 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1709)) = 3 * 1709) : False := by  -- q = 1709: 17 divides 67+1 and P34+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 7206943846302214762793855636059411 (3 * 1709) pr_7206943846302214762793855636059411 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 7206943846302214762793855636059411 s17 (bg67 B) gB0 (by decide +kernel)

theorem k1723 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1723)) = 3 * 1723) : False := by  -- q = 1723: 7 divides 6533617+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g6533617 := bT2 B 6533617 (3 * 1723) pr_6533617 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 6533617 s13 g6533617 (by decide +kernel)
  exact bT3 B 7 6533617 13 s7 g6533617 g13 (by decide +kernel)

theorem k1741 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1741)) = 3 * 1741) : False := by  -- q = 1741: 17 divides 67+1 and 271+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 46166864178937015825651 (3 * 1741) pr_46166864178937015825651 (by decide +kernel) (by decide +kernel) hd
  have g271 := bT1 B 271 46166864178937015825651 s271 gB0 (by decide +kernel)
  exact bT3 B 17 67 271 s17 (bg67 B) g271 (by decide +kernel)

theorem k1747 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1747)) = 3 * 1747) : False := by  -- q = 1747: 67 divides 3^11+1 and 68071+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1016572313 (3 * 1747) pr_1016572313 (by decide +kernel) (by decide +kernel) hd
  have g68071 := bT1 B 68071 1016572313 s68071 gB0 (by decide +kernel)
  exact bT8 B 67 68071 s67 g68071 (by decide +kernel)

theorem k1753 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1753)) = 3 * 1753) : False := by  -- q = 1753: 7^2 divides 35279+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 238221319860577 (3 * 1753) pr_238221319860577 (by decide +kernel) (by decide +kernel) hd
  have g35279 := bT1 B 35279 238221319860577 s35279 gB0 (by decide +kernel)
  exact bT6 B 7 35279 s7 g35279 (by decide +kernel)

theorem k1777 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1777)) = 3 * 1777) : False := by  -- q = 1777: 7 divides 83+1 and 41+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g5160409 := bT2 B 5160409 (3 * 1777) pr_5160409 (by decide +kernel) (by decide +kernel) hd
  have g491 := bT1 B 491 5160409 s491 g5160409 (by decide +kernel)
  have g41 := bT1 B 41 491 s41 g491 (by decide +kernel)
  exact bT3 B 7 83 41 s7 (bg83 B) g41 (by decide +kernel)

theorem k1783 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1783)) = 3 * 1783) : False := by  -- q = 1783: 13 divides 21397+1 and 103+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g42793 := bT2 B 42793 (3 * 1783) s42793 (by decide +kernel) (by decide +kernel) hd
  have g21397 := bT1 B 21397 42793 s21397 g42793 (by decide +kernel)
  have g823 := bT1 B 823 21397 s823 g21397 (by decide +kernel)
  have g103 := bT1 B 103 823 s103 g823 (by decide +kernel)
  exact bT3 B 13 21397 103 s13 g21397 g103 (by decide +kernel)

theorem k1787 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1787)) = 3 * 1787) : False := by  -- q = 1787: 7 divides 10723+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g10723 := bT2 B 10723 (3 * 1787) s10723 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 10723 83 s7 g10723 (bg83 B) (by decide +kernel)

theorem k1801 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1801)) = 3 * 1801) : False := by  -- q = 1801: 67 divides 3^11+1 and 937+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1766043252769 (3 * 1801) pr_1766043252769 (by decide +kernel) (by decide +kernel) hd
  have g1873 := bT1 B 1873 1766043252769 s1873 gB0 (by decide +kernel)
  have g937 := bT1 B 937 1873 s937 g1873 (by decide +kernel)
  exact bT8 B 67 937 s67 g937 (by decide +kernel)

theorem k1811 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1811)) = 3 * 1811) : False := by  -- q = 1811: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g10867 := bT2 B 10867 (3 * 1811) s10867 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 10867 s13 g10867 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k1831 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1831)) = 3 * 1831) : False := by  -- q = 1831: 67 divides 3^11+1 and 10987+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g10987 := bT2 B 10987 (3 * 1831) s10987 (by decide +kernel) (by decide +kernel) hd
  exact bT8 B 67 10987 s67 g10987 (by decide +kernel)

theorem k1847 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1847)) = 3 * 1847) : False := by  -- q = 1847: 17 divides 67+1 and 11083+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g11083 := bT2 B 11083 (3 * 1847) s11083 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 11083 s17 (bg67 B) g11083 (by decide +kernel)

theorem k1861 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1861)) = 3 * 1861) : False := by  -- q = 1861: 7 divides 83+1 and 181+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g78163 := bT2 B 78163 (3 * 1861) s78163 (by decide +kernel) (by decide +kernel) hd
  have g19541 := bT1 B 19541 78163 s19541 g78163 (by decide +kernel)
  have g3257 := bT1 B 3257 19541 s3257 g19541 (by decide +kernel)
  have g181 := bT1 B 181 3257 s181 g3257 (by decide +kernel)
  exact bT3 B 7 83 181 s7 (bg83 B) g181 (by decide +kernel)

theorem k1867 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1867)) = 3 * 1867) : False := by  -- q = 1867: 5 divides 239827826219+1 and 619+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 239827826219 (3 * 1867) pr_239827826219 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 3997130437 239827826219 pr_3997130437 gB0 (by decide +kernel)
  have g4951 := bT1 B 4951 3997130437 s4951 gB1 (by decide +kernel)
  have g619 := bT1 B 619 4951 s619 g4951 (by decide +kernel)
  exact bT3 B 5 239827826219 619 s5 gB0 g619 (by decide +kernel)

theorem k1873 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1873)) = 3 * 1873) : False := by  -- q = 1873: 17 divides 67+1 and 883+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g123619 := bT2 B 123619 (3 * 1873) pr_123619 (by decide +kernel) (by decide +kernel) hd
  have g883 := bT1 B 883 123619 s883 g123619 (by decide +kernel)
  exact bT3 B 17 67 883 s17 (bg67 B) g883 (by decide +kernel)

theorem k1877 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1877)) = 3 * 1877) : False := by  -- q = 1877: 7 divides 29991576929+1 and 1347331+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 29991576929 (3 * 1877) pr_29991576929 (by decide +kernel) (by decide +kernel) hd
  have g2694661 := bT1 B 2694661 29991576929 pr_2694661 gB0 (by decide +kernel)
  have g1347331 := bT1 B 1347331 2694661 pr_1347331 g2694661 (by decide +kernel)
  exact bT3 B 7 29991576929 1347331 s7 gB0 g1347331 (by decide +kernel)

theorem k1879 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1879)) = 3 * 1879) : False := by  -- q = 1879: 5^2 divides 4371516049+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 4371516049 (3 * 1879) pr_4371516049 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 4371516049 s5 gB0 (by decide +kernel)

theorem k1901 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1901)) = 3 * 1901) : False := by  -- q = 1901: 13 divides 44563+1 and 857+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g3832417 := bT2 B 3832417 (3 * 1901) pr_3832417 (by decide +kernel) (by decide +kernel) hd
  have g44563 := bT1 B 44563 3832417 s44563 g3832417 (by decide +kernel)
  have g857 := bT1 B 857 44563 s857 g44563 (by decide +kernel)
  exact bT3 B 13 44563 857 s13 g44563 g857 (by decide +kernel)

theorem k1907 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1907)) = 3 * 1907) : False := by  -- q = 1907: 7 divides 977101033+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g977101033 := bT2 B 977101033 (3 * 1907) pr_977101033 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 977101033 s13 g977101033 (by decide +kernel)
  exact bT3 B 7 977101033 13 s7 g977101033 g13 (by decide +kernel)

theorem k1913 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1913)) = 3 * 1913) : False := by  -- q = 1913: 5 divides 29+1 and 1979+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g229561 := bT2 B 229561 (3 * 1913) pr_229561 (by decide +kernel) (by decide +kernel) hd
  have g114781 := bT1 B 114781 229561 pr_114781 g229561 (by decide +kernel)
  have g29 := bT1 B 29 114781 s29 g114781 (by decide +kernel)
  have g1979 := bT1 B 1979 114781 s1979 g114781 (by decide +kernel)
  exact bT3 B 5 29 1979 s5 g29 g1979 (by decide +kernel)

theorem k1931 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1931)) = 3 * 1931) : False := by  -- q = 1931: 7 divides 2897+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g11587 := bT2 B 11587 (3 * 1931) s11587 (by decide +kernel) (by decide +kernel) hd
  have g2897 := bT1 B 2897 11587 s2897 g11587 (by decide +kernel)
  exact bT3 B 7 2897 83 s7 g2897 (bg83 B) (by decide +kernel)

theorem k1951 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1951)) = 3 * 1951) : False := by  -- q = 1951: 7^2 divides 234121+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g234121 := bT2 B 234121 (3 * 1951) pr_234121 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 7 234121 s7 g234121 (by decide +kernel)

theorem k1993 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1993)) = 3 * 1993) : False := by  -- q = 1993: 5^2 divides P14+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 36222812839099 (3 * 1993) pr_36222812839099 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 36222812839099 s5 gB0 (by decide +kernel)

theorem k1997 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1997)) = 3 * 1997) : False := by  -- q = 1997: 5^2 divides 3163249+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g6326497 := bT2 B 6326497 (3 * 1997) pr_6326497 (by decide +kernel) (by decide +kernel) hd
  have g3163249 := bT1 B 3163249 6326497 pr_3163249 g6326497 (by decide +kernel)
  exact bT6 B 5 3163249 s5 g3163249 (by decide +kernel)

theorem k1999 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 1999)) = 3 * 1999) : False := by  -- q = 1999: 17 divides 67+1 and P24+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 149239540543549140033403 (3 * 1999) pr_149239540543549140033403 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 149239540543549140033403 s17 (bg67 B) gB0 (by decide +kernel)

theorem k2003 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2003)) = 3 * 2003) : False := by  -- q = 2003: 17 divides 67+1 and 222717577+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g222717577 := bT2 B 222717577 (3 * 2003) pr_222717577 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 222717577 s17 (bg67 B) g222717577 (by decide +kernel)

theorem k2011 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2011)) = 3 * 2011) : False := by  -- q = 2011: 7 divides 83+1 and 419+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g60331 := bT2 B 60331 (3 * 2011) s60331 (by decide +kernel) (by decide +kernel) hd
  have g15083 := bT1 B 15083 60331 s15083 g60331 (by decide +kernel)
  have g419 := bT1 B 419 15083 s419 g15083 (by decide +kernel)
  exact bT3 B 7 83 419 s7 (bg83 B) g419 (by decide +kernel)

theorem k2039 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2039)) = 3 * 2039) : False := by  -- q = 2039: 5^2 divides 5752390099+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 5752390099 (3 * 2039) pr_5752390099 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 5752390099 s5 gB0 (by decide +kernel)

theorem k2053 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2053)) = 3 * 2053) : False := by  -- q = 2053: 389 divides 13466353763+1 and 2884823+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 13466353763 (3 * 2053) pr_13466353763 (by decide +kernel) (by decide +kernel) hd
  have g2884823 := bT1 B 2884823 13466353763 pr_2884823 gB0 (by decide +kernel)
  exact bT3 B 389 13466353763 2884823 s389 gB0 g2884823 (by decide +kernel)

theorem k2063 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2063)) = 3 * 2063) : False := by  -- q = 2063: 5 divides 12379+1 and 619+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g12379 := bT2 B 12379 (3 * 2063) s12379 (by decide +kernel) (by decide +kernel) hd
  have g619 := bT1 B 619 12379 s619 g12379 (by decide +kernel)
  exact bT3 B 5 12379 619 s5 g12379 g619 (by decide +kernel)

theorem k2083 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2083)) = 3 * 2083) : False := by  -- q = 2083: 7^2 divides 109661+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g104616593 := bT2 B 104616593 (3 * 2083) pr_104616593 (by decide +kernel) (by decide +kernel) hd
  have g109661 := bT1 B 109661 104616593 pr_109661 g104616593 (by decide +kernel)
  exact bT6 B 7 109661 s7 g109661 (by decide +kernel)

theorem k2087 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2087)) = 3 * 2087) : False := by  -- q = 2087: 17 divides 67+1 and P20+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 21788441291815605721 (3 * 2087) pr_21788441291815605721 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 21788441291815605721 s17 (bg67 B) gB0 (by decide +kernel)

theorem k2089 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2089)) = 3 * 2089) : False := by  -- q = 2089: 5^2 divides 76106449+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g76106449 := bT2 B 76106449 (3 * 2089) pr_76106449 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 76106449 s5 g76106449 (by decide +kernel)

theorem k2111 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2111)) = 3 * 2111) : False := by  -- q = 2111: 7 divides 788929421881+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 788929421881 (3 * 2111) pr_788929421881 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 788929421881 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem k2113 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2113)) = 3 * 2113) : False := by  -- q = 2113: 31^2 divides 40361+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1782713794732903616473 (3 * 2113) pr_1782713794732903616473 (by decide +kernel) (by decide +kernel) hd
  have g18888941 := bT1 B 18888941 1782713794732903616473 pr_18888941 gB0 (by decide +kernel)
  have g3148157 := bT1 B 3148157 18888941 pr_3148157 g18888941 (by decide +kernel)
  have g40361 := bT1 B 40361 3148157 s40361 g3148157 (by decide +kernel)
  exact bT6 B 31 40361 s31 g40361 (by decide +kernel)

theorem k2131 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2131)) = 3 * 2131) : False := by  -- q = 2131: 17 divides 67+1 and 10485973+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g461382811 := bT2 B 461382811 (3 * 2131) pr_461382811 (by decide +kernel) (by decide +kernel) hd
  have g10485973 := bT1 B 10485973 461382811 pr_10485973 g461382811 (by decide +kernel)
  exact bT3 B 17 67 10485973 s17 (bg67 B) g10485973 (by decide +kernel)

theorem k2137 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2137)) = 3 * 2137) : False := by  -- q = 2137: 7 divides 83+1 and 307+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 701196897854659 (3 * 2137) pr_701196897854659 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 35059844892733 701196897854659 pr_35059844892733 gB0 (by decide +kernel)
  have g307 := bT1 B 307 35059844892733 s307 gB1 (by decide +kernel)
  exact bT3 B 7 83 307 s7 (bg83 B) g307 (by decide +kernel)

theorem k2143 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2143)) = 3 * 2143) : False := by  -- q = 2143: 5 divides 115734859+1 and 42239+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g115734859 := bT2 B 115734859 (3 * 2143) pr_115734859 (by decide +kernel) (by decide +kernel) hd
  have g42239 := bT1 B 42239 115734859 s42239 g115734859 (by decide +kernel)
  exact bT3 B 5 115734859 42239 s5 g115734859 g42239 (by decide +kernel)

theorem k2161 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2161)) = 3 * 2161) : False := by  -- q = 2161: 7 divides P13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1240799816297 (3 * 2161) pr_1240799816297 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 1240799816297 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem k2179 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2179)) = 3 * 2179) : False := by  -- q = 2179: 11^2 divides 241+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g104593 := bT2 B 104593 (3 * 2179) pr_104593 (by decide +kernel) (by decide +kernel) hd
  have g241 := bT1 B 241 104593 s241 g104593 (by decide +kernel)
  exact bT6 B 11 241 s11 g241 (by decide +kernel)

theorem k2207 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2207)) = 3 * 2207) : False := by  -- q = 2207: 5 divides 119179+1 and 59+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g119179 := bT2 B 119179 (3 * 2207) pr_119179 (by decide +kernel) (by decide +kernel) hd
  have g59 := bT1 B 59 119179 s59 g119179 (by decide +kernel)
  exact bT3 B 5 119179 59 s5 g119179 g59 (by decide +kernel)

theorem k2213 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2213)) = 3 * 2213) : False := by  -- q = 2213: 13 divides 18719089+1 and 311+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2687770147049092830230886939357703599881 (3 * 2213) pr_2687770147049092830230886939357703599881 (by decide +kernel) (by decide +kernel) hd
  have g18719089 := bT1 B 18719089 2687770147049092830230886939357703599881 pr_18719089 gB0 (by decide +kernel)
  have g311 := bT1 B 311 18719089 s311 g18719089 (by decide +kernel)
  exact bT3 B 13 18719089 311 s13 g18719089 g311 (by decide +kernel)

theorem k2251 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2251)) = 3 * 2251) : False := by  -- q = 2251: 5 divides 1188529+1 and 16979+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1188529 := bT2 B 1188529 (3 * 2251) pr_1188529 (by decide +kernel) (by decide +kernel) hd
  have g16979 := bT1 B 16979 1188529 s16979 g1188529 (by decide +kernel)
  exact bT3 B 5 1188529 16979 s5 g1188529 g16979 (by decide +kernel)

theorem k2267 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2267)) = 3 * 2267) : False := by  -- q = 2267: 5 divides 54409+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g54409 := bT2 B 54409 (3 * 2267) s54409 (by decide +kernel) (by decide +kernel) hd
  have g5441 := bT1 B 5441 54409 s5441 g54409 (by decide +kernel)
  have g907 := bT1 B 907 5441 s907 g5441 (by decide +kernel)
  have g227 := bT1 B 227 907 s227 g907 (by decide +kernel)
  have g19 := bT1 B 19 227 s19 g227 (by decide +kernel)
  exact bT3 B 5 54409 19 s5 g54409 g19 (by decide +kernel)

theorem k2281 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2281)) = 3 * 2281) : False := by  -- q = 2281: 5 divides 862219+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g862219 := bT2 B 862219 (3 * 2281) pr_862219 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 862219 s19 g862219 (by decide +kernel)
  exact bT3 B 5 862219 19 s5 g862219 g19 (by decide +kernel)

theorem k2287 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2287)) = 3 * 2287) : False := by  -- q = 2287: 5 divides 19+1 and 419+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g140623057 := bT2 B 140623057 (3 * 2287) pr_140623057 (by decide +kernel) (by decide +kernel) hd
  have g3057023 := bT1 B 3057023 140623057 pr_3057023 g140623057 (by decide +kernel)
  have g19 := bT1 B 19 3057023 s19 g3057023 (by decide +kernel)
  have g419 := bT1 B 419 3057023 s419 g3057023 (by decide +kernel)
  exact bT3 B 5 19 419 s5 g19 g419 (by decide +kernel)

theorem k2297 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2297)) = 3 * 2297) : False := by  -- q = 2297: 5 divides 19+1 and 29+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 123738783396358829105652920689392586364083 (3 * 2297) pr_123738783396358829105652920689392586364083 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 123738783396358829105652920689392586364083 s19 gB0 (by decide +kernel)
  have g29 := bT1 B 29 123738783396358829105652920689392586364083 s29 gB0 (by decide +kernel)
  exact bT3 B 5 19 29 s5 g19 g29 (by decide +kernel)

theorem k2309 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2309)) = 3 * 2309) : False := by  -- q = 2309: 7 divides 83+1 and 2897+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g80408617 := bT2 B 80408617 (3 * 2309) pr_80408617 (by decide +kernel) (by decide +kernel) hd
  have g156437 := bT1 B 156437 80408617 pr_156437 g80408617 (by decide +kernel)
  have g2897 := bT1 B 2897 156437 s2897 g156437 (by decide +kernel)
  exact bT3 B 7 83 2897 s7 (bg83 B) g2897 (by decide +kernel)

theorem k2311 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2311)) = 3 * 2311) : False := by  -- q = 2311: 19 divides 37+1 and 379+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 10445424193 (3 * 2311) pr_10445424193 (by decide +kernel) (by decide +kernel) hd
  have g37 := bT1 B 37 10445424193 s37 gB0 (by decide +kernel)
  have g379 := bT1 B 379 10445424193 s379 gB0 (by decide +kernel)
  exact bT3 B 19 37 379 s19 g37 g379 (by decide +kernel)

theorem k2351 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2351)) = 3 * 2351) : False := by  -- q = 2351: 7^2 divides 3527+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g14107 := bT2 B 14107 (3 * 2351) s14107 (by decide +kernel) (by decide +kernel) hd
  have g3527 := bT1 B 3527 14107 s3527 g14107 (by decide +kernel)
  exact bT6 B 7 3527 s7 g3527 (by decide +kernel)

theorem k2371 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2371)) = 3 * 2371) : False := by  -- q = 2371: 5 divides 113809+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g113809 := bT2 B 113809 (3 * 2371) pr_113809 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 113809 s19 g113809 (by decide +kernel)
  exact bT3 B 5 113809 19 s5 g113809 g19 (by decide +kernel)

theorem k2377 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2377)) = 3 * 2377) : False := by  -- q = 2377: 5 divides 19+1 and 11489+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g42787 := bT2 B 42787 (3 * 2377) s42787 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 42787 s19 g42787 (by decide +kernel)
  have g137867 := bT2 B 137867 (3 * 2377) pr_137867 (by decide +kernel) (by decide +kernel) hd
  have g11489 := bT1 B 11489 137867 s11489 g137867 (by decide +kernel)
  exact bT3 B 5 19 11489 s5 g19 g11489 (by decide +kernel)

theorem k2389 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2389)) = 3 * 2389) : False := by  -- q = 2389: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g43003 := bT2 B 43003 (3 * 2389) s43003 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 43003 s13 g43003 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k2411 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2411)) = 3 * 2411) : False := by  -- q = 2411: 13 divides 35239177+1 and 1355353+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g35239177 := bT2 B 35239177 (3 * 2411) pr_35239177 (by decide +kernel) (by decide +kernel) hd
  have g1355353 := bT1 B 1355353 35239177 pr_1355353 g35239177 (by decide +kernel)
  exact bT3 B 13 35239177 1355353 s13 g35239177 g1355353 (by decide +kernel)

theorem k2417 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2417)) = 3 * 2417) : False := by  -- q = 2417: 7 divides 20599336897+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 20599336897 (3 * 2417) pr_20599336897 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 20599336897 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem k2423 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2423)) = 3 * 2423) : False := by  -- q = 2423: 5 divides 4736839+1 and 79+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g909473051 := bT2 B 909473051 (3 * 2423) pr_909473051 (by decide +kernel) (by decide +kernel) hd
  have g75789421 := bT1 B 75789421 909473051 pr_75789421 g909473051 (by decide +kernel)
  have g37894711 := bT1 B 37894711 75789421 pr_37894711 g75789421 (by decide +kernel)
  have g4736839 := bT1 B 4736839 37894711 pr_4736839 g37894711 (by decide +kernel)
  have g79 := bT1 B 79 4736839 s79 g4736839 (by decide +kernel)
  exact bT3 B 5 4736839 79 s5 g4736839 g79 (by decide +kernel)

theorem k2437 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2437)) = 3 * 2437) : False := by  -- q = 2437: 5^2 divides 499+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g43867 := bT2 B 43867 (3 * 2437) s43867 (by decide +kernel) (by decide +kernel) hd
  have g997 := bT1 B 997 43867 s997 g43867 (by decide +kernel)
  have g499 := bT1 B 499 997 s499 g997 (by decide +kernel)
  exact bT6 B 5 499 s5 g499 (by decide +kernel)

theorem k2459 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2459)) = 3 * 2459) : False := by  -- q = 2459: 11 divides 8970433+1 and 407747+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g8970433 := bT2 B 8970433 (3 * 2459) pr_8970433 (by decide +kernel) (by decide +kernel) hd
  have g407747 := bT1 B 407747 8970433 pr_407747 g8970433 (by decide +kernel)
  exact bT3 B 11 8970433 407747 s11 g8970433 g407747 (by decide +kernel)

theorem k2467 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2467)) = 3 * 2467) : False := by  -- q = 2467: 5 divides 139+1 and 44879+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 3511350269818735774862681 (3 * 2467) pr_3511350269818735774862681 (by decide +kernel) (by decide +kernel) hd
  have g139 := bT1 B 139 3511350269818735774862681 s139 gB0 (by decide +kernel)
  have g44879 := bT1 B 44879 3511350269818735774862681 s44879 gB0 (by decide +kernel)
  exact bT3 B 5 139 44879 s5 g139 g44879 (by decide +kernel)

theorem k2473 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2473)) = 3 * 2473) : False := by  -- q = 2473: 5 divides 732769+1 and 59+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g19051993 := bT2 B 19051993 (3 * 2473) pr_19051993 (by decide +kernel) (by decide +kernel) hd
  have g732769 := bT1 B 732769 19051993 pr_732769 g19051993 (by decide +kernel)
  have g73277 := bT1 B 73277 732769 s73277 g732769 (by decide +kernel)
  have g59 := bT1 B 59 73277 s59 g73277 (by decide +kernel)
  exact bT3 B 5 732769 59 s5 g732769 g59 (by decide +kernel)

theorem k2521 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2521)) = 3 * 2521) : False := by  -- q = 2521: 5^2 divides 11314249+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g11314249 := bT2 B 11314249 (3 * 2521) pr_11314249 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 11314249 s5 g11314249 (by decide +kernel)

theorem k2531 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2531)) = 3 * 2531) : False := by  -- q = 2531: 7 divides 41+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g75931 := bT2 B 75931 (3 * 2531) s75931 (by decide +kernel) (by decide +kernel) hd
  have g41 := bT1 B 41 75931 s41 g75931 (by decide +kernel)
  exact bT3 B 7 41 83 s7 g41 (bg83 B) (by decide +kernel)

theorem k2539 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2539)) = 3 * 2539) : False := by  -- q = 2539: 5^2 divides 599+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1401529 := bT2 B 1401529 (3 * 2539) pr_1401529 (by decide +kernel) (by decide +kernel) hd
  have g10781 := bT1 B 10781 1401529 s10781 g1401529 (by decide +kernel)
  have g599 := bT1 B 599 10781 s599 g10781 (by decide +kernel)
  exact bT6 B 5 599 s5 g599 (by decide +kernel)

theorem k2551 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2551)) = 3 * 2551) : False := by  -- q = 2551: 5 divides 89+1 and 109+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g15307 := bT2 B 15307 (3 * 2551) s15307 (by decide +kernel) (by decide +kernel) hd
  have g89 := bT1 B 89 15307 s89 g15307 (by decide +kernel)
  have g3321403 := bT2 B 3321403 (3 * 2551) pr_3321403 (by decide +kernel) (by decide +kernel) hd
  have g15667 := bT1 B 15667 3321403 s15667 g3321403 (by decide +kernel)
  have g3917 := bT1 B 3917 15667 s3917 g15667 (by decide +kernel)
  have g653 := bT1 B 653 3917 s653 g3917 (by decide +kernel)
  have g109 := bT1 B 109 653 s109 g653 (by decide +kernel)
  exact bT3 B 5 89 109 s5 g89 g109 (by decide +kernel)

theorem k2557 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2557)) = 3 * 2557) : False := by  -- q = 2557: 17 divides 67+1 and 101+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2910853003 (3 * 2557) pr_2910853003 (by decide +kernel) (by decide +kernel) hd
  have g23474621 := bT1 B 23474621 2910853003 pr_23474621 gB0 (by decide +kernel)
  have g101 := bT1 B 101 23474621 s101 g23474621 (by decide +kernel)
  exact bT3 B 17 67 101 s17 (bg67 B) g101 (by decide +kernel)

theorem k2591 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2591)) = 3 * 2591) : False := by  -- q = 2591: 5^2 divides 149+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 20946695947 (3 * 2591) pr_20946695947 (by decide +kernel) (by decide +kernel) hd
  have g149 := bT1 B 149 20946695947 s149 gB0 (by decide +kernel)
  exact bT6 B 5 149 s5 g149 (by decide +kernel)

theorem k2593 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2593)) = 3 * 2593) : False := by  -- q = 2593: 43^2 divides 1889677+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 65390382907 (3 * 2593) pr_65390382907 (by decide +kernel) (by decide +kernel) hd
  have g1889677 := bT1 B 1889677 65390382907 pr_1889677 gB0 (by decide +kernel)
  exact bT6 B 43 1889677 s43 g1889677 (by decide +kernel)

theorem k2617 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2617)) = 3 * 2617) : False := by  -- q = 2617: 5^2 divides 6599+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 22665334537 (3 * 2617) pr_22665334537 (by decide +kernel) (by decide +kernel) hd
  have g6599 := bT1 B 6599 22665334537 s6599 gB0 (by decide +kernel)
  exact bT6 B 5 6599 s5 g6599 (by decide +kernel)

theorem k2621 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2621)) = 3 * 2621) : False := by  -- q = 2621: 5 divides P14+1 and 389+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 43604081609419 (3 * 2621) pr_43604081609419 (by decide +kernel) (by decide +kernel) hd
  have g389 := bT1 B 389 43604081609419 s389 gB0 (by decide +kernel)
  exact bT3 B 5 43604081609419 389 s5 gB0 g389 (by decide +kernel)

theorem k2633 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2633)) = 3 * 2633) : False := by  -- q = 2633: 7^2 divides 293+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g2701459 := bT2 B 2701459 (3 * 2633) pr_2701459 (by decide +kernel) (by decide +kernel) hd
  have g293 := bT1 B 293 2701459 s293 g2701459 (by decide +kernel)
  exact bT6 B 7 293 s7 g293 (by decide +kernel)

theorem k2657 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2657)) = 3 * 2657) : False := by  -- q = 2657: 5 divides 26339+1 and 439+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1211593 := bT2 B 1211593 (3 * 2657) pr_1211593 (by decide +kernel) (by decide +kernel) hd
  have g26339 := bT1 B 26339 1211593 s26339 g1211593 (by decide +kernel)
  have g439 := bT1 B 439 26339 s439 g26339 (by decide +kernel)
  exact bT3 B 5 26339 439 s5 g26339 g439 (by decide +kernel)

theorem k2659 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2659)) = 3 * 2659) : False := by  -- q = 2659: 7^2 divides 56912491481+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 56912491481 (3 * 2659) pr_56912491481 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 7 56912491481 s7 gB0 (by decide +kernel)

theorem k2663 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2663)) = 3 * 2663) : False := by  -- q = 2663: 5 divides 19+1 and 29+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 18110827228633 (3 * 2663) pr_18110827228633 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 18110827228633 s19 gB0 (by decide +kernel)
  have g29 := bT1 B 29 18110827228633 s29 gB0 (by decide +kernel)
  exact bT3 B 5 19 29 s5 g19 g29 (by decide +kernel)

theorem k2671 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2671)) = 3 * 2671) : False := by  -- q = 2671: 5 divides 19+1 and 33739+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1282081 := bT2 B 1282081 (3 * 2671) pr_1282081 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 1282081 s19 g1282081 (by decide +kernel)
  have g33739 := bT1 B 33739 1282081 s33739 g1282081 (by decide +kernel)
  exact bT3 B 5 19 33739 s5 g19 g33739 (by decide +kernel)

theorem k2677 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2677)) = 3 * 2677) : False := by  -- q = 2677: 11 divides 109+1 and 4157+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 98771333443337 (3 * 2677) pr_98771333443337 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 16461888907223 98771333443337 pr_16461888907223 gB0 (by decide +kernel)
  have g109 := bT1 B 109 16461888907223 s109 gB1 (by decide +kernel)
  have g4157 := bT1 B 4157 16461888907223 s4157 gB1 (by decide +kernel)
  exact bT3 B 11 109 4157 s11 g109 g4157 (by decide +kernel)

theorem k2683 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2683)) = 3 * 2683) : False := by  -- q = 2683: 17 divides 67+1 and 291160801+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 250398288859 (3 * 2683) pr_250398288859 (by decide +kernel) (by decide +kernel) hd
  have g291160801 := bT1 B 291160801 250398288859 pr_291160801 gB0 (by decide +kernel)
  exact bT3 B 17 67 291160801 s17 (bg67 B) g291160801 (by decide +kernel)

theorem k2687 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2687)) = 3 * 2687) : False := by  -- q = 2687: 5^2 divides 6449+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g64489 := bT2 B 64489 (3 * 2687) s64489 (by decide +kernel) (by decide +kernel) hd
  have g6449 := bT1 B 6449 64489 s6449 g64489 (by decide +kernel)
  exact bT6 B 5 6449 s5 g6449 (by decide +kernel)

theorem k2713 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2713)) = 3 * 2713) : False := by  -- q = 2713: 13 divides 181+1 and 6739771+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 24397971019 (3 * 2713) pr_24397971019 (by decide +kernel) (by decide +kernel) hd
  have g181 := bT1 B 181 24397971019 s181 gB0 (by decide +kernel)
  have g6739771 := bT1 B 6739771 24397971019 pr_6739771 gB0 (by decide +kernel)
  exact bT3 B 13 181 6739771 s13 g181 g6739771 (by decide +kernel)

theorem k2729 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2729)) = 3 * 2729) : False := by  -- q = 2729: 5 divides 179+1 and 3659+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g1309921 := bT2 B 1309921 (3 * 2729) pr_1309921 (by decide +kernel) (by decide +kernel) hd
  have g179 := bT1 B 179 1309921 s179 g1309921 (by decide +kernel)
  have g3659 := bT1 B 3659 1309921 s3659 g1309921 (by decide +kernel)
  exact bT3 B 5 179 3659 s5 g179 g3659 (by decide +kernel)

theorem k2731 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2731)) = 3 * 2731) : False := by  -- q = 2731: 7 divides 551919675313+1 and 41+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 551919675313 (3 * 2731) pr_551919675313 (by decide +kernel) (by decide +kernel) hd
  have g163 := bT1 B 163 551919675313 s163 gB0 (by decide +kernel)
  have g41 := bT1 B 41 163 s41 g163 (by decide +kernel)
  exact bT3 B 7 551919675313 41 s7 gB0 g41 (by decide +kernel)

theorem k2749 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2749)) = 3 * 2749) : False := by  -- q = 2749: 17 divides 67+1 and P22+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 3566955543654474898601 (3 * 2749) pr_3566955543654474898601 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 3566955543654474898601 s17 (bg67 B) gB0 (by decide +kernel)

theorem k2767 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2767)) = 3 * 2767) : False := by  -- q = 2767: 7 divides 16603+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g16603 := bT2 B 16603 (3 * 2767) s16603 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 16603 83 s7 g16603 (bg83 B) (by decide +kernel)

theorem k2777 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2777)) = 3 * 2777) : False := by  -- q = 2777: 5 divides 419+1 and 2309+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g59983201 := bT2 B 59983201 (3 * 2777) pr_59983201 (by decide +kernel) (by decide +kernel) hd
  have g419 := bT1 B 419 59983201 s419 g59983201 (by decide +kernel)
  have g2309 := bT1 B 2309 59983201 s2309 g59983201 (by decide +kernel)
  exact bT3 B 5 419 2309 s5 g419 g2309 (by decide +kernel)

theorem k2789 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2789)) = 3 * 2789) : False := by  -- q = 2789: 7^2 divides 23813+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 31403068261945627123 (3 * 2789) pr_31403068261945627123 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 4421295986411 31403068261945627123 pr_4421295986411 gB0 (by decide +kernel)
  have g23813 := bT1 B 23813 4421295986411 s23813 gB1 (by decide +kernel)
  exact bT6 B 7 23813 s7 g23813 (by decide +kernel)

theorem k2797 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2797)) = 3 * 2797) : False := by  -- q = 2797: 5 divides 59+1 and 244619+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g28865041 := bT2 B 28865041 (3 * 2797) pr_28865041 (by decide +kernel) (by decide +kernel) hd
  have g59 := bT1 B 59 28865041 s59 g28865041 (by decide +kernel)
  have g244619 := bT1 B 244619 28865041 pr_244619 g28865041 (by decide +kernel)
  exact bT3 B 5 59 244619 s5 g59 g244619 (by decide +kernel)

theorem k2801 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2801)) = 3 * 2801) : False := by  -- q = 2801: 331 divides 661+1 and 911833932313+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 911833932313 (3 * 2801) pr_911833932313 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 331 661 911833932313 s331 (bg661 B) gB0 (by decide +kernel)

theorem k2803 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2803)) = 3 * 2803) : False := by  -- q = 2803: 5 divides 353179+1 and 17659+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g353179 := bT2 B 353179 (3 * 2803) pr_353179 (by decide +kernel) (by decide +kernel) hd
  have g17659 := bT1 B 17659 353179 s17659 g353179 (by decide +kernel)
  exact bT3 B 5 353179 17659 s5 g353179 g17659 (by decide +kernel)

theorem k2833 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2833)) = 3 * 2833) : False := by  -- q = 2833: 7 divides 11455360153+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 11455360153 (3 * 2833) pr_11455360153 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 11455360153 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem k2843 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2843)) = 3 * 2843) : False := by  -- q = 2843: 13^2 divides 337+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 69681892131211571 (3 * 2843) pr_69681892131211571 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 3019669445797 69681892131211571 pr_3019669445797 gB0 (by decide +kernel)
  have g14153 := bT1 B 14153 3019669445797 s14153 gB1 (by decide +kernel)
  have g337 := bT1 B 337 14153 s337 g14153 (by decide +kernel)
  exact bT6 B 13 337 s13 g337 (by decide +kernel)

theorem k2857 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2857)) = 3 * 2857) : False := by  -- q = 2857: 19 divides 37+1 and 113+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g342841 := bT2 B 342841 (3 * 2857) pr_342841 (by decide +kernel) (by decide +kernel) hd
  have g37 := bT1 B 37 342841 s37 g342841 (by decide +kernel)
  have g113 := bT1 B 113 342841 s113 g342841 (by decide +kernel)
  exact bT3 B 19 37 113 s19 g37 g113 (by decide +kernel)

theorem k2861 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2861)) = 3 * 2861) : False := by  -- q = 2861: 83 divides 8171017+1 and 331+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g8171017 := bT2 B 8171017 (3 * 2861) pr_8171017 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 83 8171017 331 s83 g8171017 (bg331 B) (by decide +kernel)

theorem k2879 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2879)) = 3 * 2879) : False := by  -- q = 2879: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g86371 := bT2 B 86371 (3 * 2879) s86371 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 86371 s13 g86371 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k2887 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2887)) = 3 * 2887) : False := by  -- q = 2887: 7^2 divides P23+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 25414205653981199156107 (3 * 2887) pr_25414205653981199156107 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 7 25414205653981199156107 s7 gB0 (by decide +kernel)

theorem k2897 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2897)) = 3 * 2897) : False := by  -- q = 2897: 7 divides 83+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g486697 := bT2 B 486697 (3 * 2897) pr_486697 (by decide +kernel) (by decide +kernel) hd
  have g6577 := bT1 B 6577 486697 s6577 g486697 (by decide +kernel)
  have g13 := bT1 B 13 6577 s13 g6577 (by decide +kernel)
  exact bT3 B 7 83 13 s7 (bg83 B) g13 (by decide +kernel)

theorem k2909 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2909)) = 3 * 2909) : False := by  -- q = 2909: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g52363 := bT2 B 52363 (3 * 2909) s52363 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 52363 s13 g52363 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k2917 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2917)) = 3 * 2917) : False := by  -- q = 2917: 17^2 divides 2311+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 165875529973286227718803 (3 * 2917) pr_165875529973286227718803 (by decide +kernel) (by decide +kernel) hd
  have g2311 := bT1 B 2311 165875529973286227718803 s2311 gB0 (by decide +kernel)
  exact bT6 B 17 2311 s17 g2311 (by decide +kernel)

theorem k2963 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2963)) = 3 * 2963) : False := by  -- q = 2963: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 23074658801 (3 * 2963) pr_23074658801 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 23074658801 s13 gB0 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k2969 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2969)) = 3 * 2969) : False := by  -- q = 2969: 67 divides 3^11+1 and 50651+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 628865200190011 (3 * 2969) pr_628865200190011 (by decide +kernel) (by decide +kernel) hd
  have g50651 := bT1 B 50651 628865200190011 s50651 gB0 (by decide +kernel)
  exact bT8 B 67 50651 s67 g50651 (by decide +kernel)

theorem k2971 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2971)) = 3 * 2971) : False := by  -- q = 2971: 11^2 divides 658158203+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2632632811 (3 * 2971) pr_2632632811 (by decide +kernel) (by decide +kernel) hd
  have g658158203 := bT1 B 658158203 2632632811 pr_658158203 gB0 (by decide +kernel)
  exact bT6 B 11 658158203 s11 g658158203 (by decide +kernel)

theorem k2999 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 2999)) = 3 * 2999) : False := by  -- q = 2999: 67 divides 3^11+1 and 4464857219+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 4464857219 (3 * 2999) pr_4464857219 (by decide +kernel) (by decide +kernel) hd
  exact bT8 B 67 4464857219 s67 gB0 (by decide +kernel)

theorem k3001 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3001)) = 3 * 3001) : False := by  -- q = 3001: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g46935641 := bT2 B 46935641 (3 * 3001) pr_46935641 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 46935641 s13 g46935641 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k3011 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3011)) = 3 * 3011) : False := by  -- q = 3011: 5 divides 596179+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g596179 := bT2 B 596179 (3 * 3011) pr_596179 (by decide +kernel) (by decide +kernel) hd
  have g2293 := bT1 B 2293 596179 s2293 g596179 (by decide +kernel)
  have g37 := bT1 B 37 2293 s37 g2293 (by decide +kernel)
  have g19 := bT1 B 19 37 s19 g37 (by decide +kernel)
  exact bT3 B 5 596179 19 s5 g596179 g19 (by decide +kernel)

theorem k3019 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3019)) = 3 * 3019) : False := by  -- q = 3019: 67 divides 3^11+1 and 21841+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g9872131 := bT2 B 9872131 (3 * 3019) pr_9872131 (by decide +kernel) (by decide +kernel) hd
  have g21841 := bT1 B 21841 9872131 s21841 g9872131 (by decide +kernel)
  exact bT8 B 67 21841 s67 g21841 (by decide +kernel)

theorem k3023 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3023)) = 3 * 3023) : False := by  -- q = 3023: 5 divides 1200300289+1 and 1428929+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2400600577 (3 * 3023) pr_2400600577 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 1200300289 2400600577 pr_1200300289 gB0 (by decide +kernel)
  have g17147147 := bT1 B 17147147 1200300289 pr_17147147 gB1 (by decide +kernel)
  have g1428929 := bT1 B 1428929 17147147 pr_1428929 g17147147 (by decide +kernel)
  exact bT3 B 5 1200300289 1428929 s5 gB1 g1428929 (by decide +kernel)

theorem k3041 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3041)) = 3 * 3041) : False := by  -- q = 3041: 17^2 divides 506327+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g2025307 := bT2 B 2025307 (3 * 3041) pr_2025307 (by decide +kernel) (by decide +kernel) hd
  have g506327 := bT1 B 506327 2025307 pr_506327 g2025307 (by decide +kernel)
  exact bT6 B 17 506327 s17 g506327 (by decide +kernel)

theorem k3049 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3049)) = 3 * 3049) : False := by  -- q = 3049: 5 divides 769+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g347587 := bT2 B 347587 (3 * 3049) pr_347587 (by decide +kernel) (by decide +kernel) hd
  have g769 := bT1 B 769 347587 s769 g347587 (by decide +kernel)
  have g113 := bT1 B 113 347587 s113 g347587 (by decide +kernel)
  have g19 := bT1 B 19 113 s19 g113 (by decide +kernel)
  exact bT3 B 5 769 19 s5 g769 g19 (by decide +kernel)

theorem k3079 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3079)) = 3 * 3079) : False := by  -- q = 3079: 13^2 divides 1013+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 62068529225246443 (3 * 3079) pr_62068529225246443 (by decide +kernel) (by decide +kernel) hd
  have g1013 := bT1 B 1013 62068529225246443 s1013 gB0 (by decide +kernel)
  exact bT6 B 13 1013 s13 g1013 (by decide +kernel)

theorem k3083 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3083)) = 3 * 3083) : False := by  -- q = 3083: 13^2 divides 337+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g882003139 := bT2 B 882003139 (3 * 3083) pr_882003139 (by decide +kernel) (by decide +kernel) hd
  have g337 := bT1 B 337 882003139 s337 g882003139 (by decide +kernel)
  exact bT6 B 13 337 s13 g337 (by decide +kernel)

theorem k3109 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3109)) = 3 * 3109) : False := by  -- q = 3109: 7 divides 167+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 127647692666371 (3 * 3109) pr_127647692666371 (by decide +kernel) (by decide +kernel) hd
  have g167 := bT1 B 167 127647692666371 s167 gB0 (by decide +kernel)
  exact bT3 B 7 167 83 s7 g167 (bg83 B) (by decide +kernel)

theorem k3119 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3119)) = 3 * 3119) : False := by  -- q = 3119: 17 divides 67+1 and P29+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 19137899930059302031474558033 (3 * 3119) pr_19137899930059302031474558033 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 19137899930059302031474558033 s17 (bg67 B) gB0 (by decide +kernel)

theorem k3163 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3163)) = 3 * 3163) : False := by  -- q = 3163: 5 divides 18979+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g18979 := bT2 B 18979 (3 * 3163) s18979 (by decide +kernel) (by decide +kernel) hd
  have g73 := bT1 B 73 18979 s73 g18979 (by decide +kernel)
  have g37 := bT1 B 37 73 s37 g73 (by decide +kernel)
  have g19 := bT1 B 19 37 s19 g37 (by decide +kernel)
  exact bT3 B 5 18979 19 s5 g18979 g19 (by decide +kernel)

theorem k3181 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3181)) = 3 * 3181) : False := by  -- q = 3181: 13^2 divides 337+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g11661547 := bT2 B 11661547 (3 * 3181) pr_11661547 (by decide +kernel) (by decide +kernel) hd
  have g337 := bT1 B 337 11661547 s337 g11661547 (by decide +kernel)
  exact bT6 B 13 337 s13 g337 (by decide +kernel)

theorem k3187 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3187)) = 3 * 3187) : False := by  -- q = 3187: 5 divides 139+1 and 84509+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g140961011 := bT2 B 140961011 (3 * 3187) pr_140961011 (by decide +kernel) (by decide +kernel) hd
  have g139 := bT1 B 139 140961011 s139 g140961011 (by decide +kernel)
  have g84509 := bT1 B 84509 140961011 s84509 g140961011 (by decide +kernel)
  exact bT3 B 5 139 84509 s5 g139 g84509 (by decide +kernel)

theorem k3229 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3229)) = 3 * 3229) : False := by  -- q = 3229: 7^2 divides 587+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g3777931 := bT2 B 3777931 (3 * 3229) pr_3777931 (by decide +kernel) (by decide +kernel) hd
  have g587 := bT1 B 587 3777931 s587 g3777931 (by decide +kernel)
  exact bT6 B 7 587 s7 g587 (by decide +kernel)

theorem k3251 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3251)) = 3 * 3251) : False := by  -- q = 3251: 17 divides 67+1 and 271+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g19507 := bT2 B 19507 (3 * 3251) s19507 (by decide +kernel) (by decide +kernel) hd
  have g4877 := bT1 B 4877 19507 s4877 g19507 (by decide +kernel)
  have g271 := bT1 B 271 4877 s271 g4877 (by decide +kernel)
  exact bT3 B 17 67 271 s17 (bg67 B) g271 (by decide +kernel)

theorem k3257 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3257)) = 3 * 3257) : False := by  -- q = 3257: 5 divides 20809+1 and 29+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 5967000268841 (3 * 3257) pr_5967000268841 (by decide +kernel) (by decide +kernel) hd
  have g20809 := bT1 B 20809 5967000268841 s20809 gB0 (by decide +kernel)
  have g2081 := bT1 B 2081 20809 s2081 g20809 (by decide +kernel)
  have g347 := bT1 B 347 2081 s347 g2081 (by decide +kernel)
  have g29 := bT1 B 29 347 s29 g347 (by decide +kernel)
  exact bT3 B 5 20809 29 s5 g20809 g29 (by decide +kernel)

theorem k3259 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3259)) = 3 * 3259) : False := by  -- q = 3259: 5 divides 274577269+1 and 3709+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g549154537 := bT2 B 549154537 (3 * 3259) pr_549154537 (by decide +kernel) (by decide +kernel) hd
  have g274577269 := bT1 B 274577269 549154537 pr_274577269 g549154537 (by decide +kernel)
  have g3709 := bT1 B 3709 274577269 s3709 g274577269 (by decide +kernel)
  exact bT3 B 5 274577269 3709 s5 g274577269 g3709 (by decide +kernel)

theorem k3271 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3271)) = 3 * 3271) : False := by  -- q = 3271: 19 divides 37+1 and 379+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 91177999777 (3 * 3271) pr_91177999777 (by decide +kernel) (by decide +kernel) hd
  have g47507 := bT1 B 47507 91177999777 s47507 gB0 (by decide +kernel)
  have g37 := bT1 B 37 47507 s37 g47507 (by decide +kernel)
  have g959627 := bT1 B 959627 91177999777 pr_959627 gB0 (by decide +kernel)
  have g379 := bT1 B 379 959627 s379 g959627 (by decide +kernel)
  exact bT3 B 19 37 379 s19 g37 g379 (by decide +kernel)

theorem k3299 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3299)) = 3 * 3299) : False := by  -- q = 3299: 5^2 divides 8599+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1627296971552536067311799707 (3 * 3299) pr_1627296971552536067311799707 (by decide +kernel) (by decide +kernel) hd
  have g8599 := bT1 B 8599 1627296971552536067311799707 s8599 gB0 (by decide +kernel)
  exact bT6 B 5 8599 s5 g8599 (by decide +kernel)

theorem k3301 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3301)) = 3 * 3301) : False := by  -- q = 3301: 17 divides 67+1 and 2719+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g620561593 := bT2 B 620561593 (3 * 3301) pr_620561593 (by decide +kernel) (by decide +kernel) hd
  have g511171 := bT1 B 511171 620561593 pr_511171 g620561593 (by decide +kernel)
  have g2719 := bT1 B 2719 511171 s2719 g511171 (by decide +kernel)
  exact bT3 B 17 67 2719 s17 (bg67 B) g2719 (by decide +kernel)

theorem k3313 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3313)) = 3 * 3313) : False := by  -- q = 3313: 5^2 divides 199+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 2351069684886647866572594278831447569 (3 * 3313) pr_2351069684886647866572594278831447569 (by decide +kernel) (by decide +kernel) hd
  have gB1 := bT1 B 235106968488664786657259427883144757 2351069684886647866572594278831447569 pr_235106968488664786657259427883144757 gB0 (by decide +kernel)
  have g199 := bT1 B 199 235106968488664786657259427883144757 s199 gB1 (by decide +kernel)
  exact bT6 B 5 199 s5 g199 (by decide +kernel)

theorem k3319 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3319)) = 3 * 3319) : False := by  -- q = 3319: 11 divides 1979+1 and 36277+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g430753097 := bT2 B 430753097 (3 * 3319) pr_430753097 (by decide +kernel) (by decide +kernel) hd
  have g1979 := bT1 B 1979 430753097 s1979 g430753097 (by decide +kernel)
  have g36277 := bT1 B 36277 430753097 s36277 g430753097 (by decide +kernel)
  exact bT3 B 11 1979 36277 s11 g1979 g36277 (by decide +kernel)

theorem k3343 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3343)) = 3 * 3343) : False := by  -- q = 3343: 5^2 divides 199+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g100291 := bT2 B 100291 (3 * 3343) pr_100291 (by decide +kernel) (by decide +kernel) hd
  have g25073 := bT1 B 25073 100291 s25073 g100291 (by decide +kernel)
  have g199 := bT1 B 199 25073 s199 g25073 (by decide +kernel)
  exact bT6 B 5 199 s5 g199 (by decide +kernel)

theorem k3359 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3359)) = 3 * 3359) : False := by  -- q = 3359: 31^2 divides P21+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 302647582643914523473 (3 * 3359) pr_302647582643914523473 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 31 302647582643914523473 s31 gB0 (by decide +kernel)

theorem k3391 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3391)) = 3 * 3391) : False := by  -- q = 3391: 13^2 divides 2014141+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g120848459 := bT2 B 120848459 (3 * 3391) pr_120848459 (by decide +kernel) (by decide +kernel) hd
  have g2014141 := bT1 B 2014141 120848459 pr_2014141 g120848459 (by decide +kernel)
  exact bT6 B 13 2014141 s13 g2014141 (by decide +kernel)

theorem k3407 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3407)) = 3 * 3407) : False := by  -- q = 3407: 5 divides 19+1 and 269+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g20443 := bT2 B 20443 (3 * 3407) s20443 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 20443 s19 g20443 (by decide +kernel)
  have g269 := bT1 B 269 20443 s269 g20443 (by decide +kernel)
  exact bT3 B 5 19 269 s5 g19 g269 (by decide +kernel)

theorem k3433 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3433)) = 3 * 3433) : False := by  -- q = 3433: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g82393 := bT2 B 82393 (3 * 3433) s82393 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 82393 s13 g82393 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k3461 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3461)) = 3 * 3461) : False := by  -- q = 3461: 5 divides 1191615379+1 and 59580769+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1191615379 (3 * 3461) pr_1191615379 (by decide +kernel) (by decide +kernel) hd
  have g59580769 := bT1 B 59580769 1191615379 pr_59580769 gB0 (by decide +kernel)
  exact bT3 B 5 1191615379 59580769 s5 gB0 g59580769 (by decide +kernel)

theorem k3463 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3463)) = 3 * 3463) : False := by  -- q = 3463: 5 divides 29+1 and 269+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 25639297067 (3 * 3463) pr_25639297067 (by decide +kernel) (by decide +kernel) hd
  have g29 := bT1 B 29 25639297067 s29 gB0 (by decide +kernel)
  have g269 := bT1 B 269 25639297067 s269 gB0 (by decide +kernel)
  exact bT3 B 5 29 269 s5 g29 g269 (by decide +kernel)

theorem k3467 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3467)) = 3 * 3467) : False := by  -- q = 3467: 17 divides 67+1 and 5429323+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g5429323 := bT2 B 5429323 (3 * 3467) pr_5429323 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 5429323 s17 (bg67 B) g5429323 (by decide +kernel)

theorem k3469 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3469)) = 3 * 3469) : False := by  -- q = 3469: 17 divides 67+1 and 271+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g4662337 := bT2 B 4662337 (3 * 3469) pr_4662337 (by decide +kernel) (by decide +kernel) hd
  have g541 := bT1 B 541 4662337 s541 g4662337 (by decide +kernel)
  have g271 := bT1 B 271 541 s271 g541 (by decide +kernel)
  exact bT3 B 17 67 271 s17 (bg67 B) g271 (by decide +kernel)

theorem k3499 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3499)) = 3 * 3499) : False := by  -- q = 3499: 5 divides 79+1 and 19+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g167953 := bT2 B 167953 (3 * 3499) pr_167953 (by decide +kernel) (by decide +kernel) hd
  have g79 := bT1 B 79 167953 s79 g167953 (by decide +kernel)
  have g1063 := bT1 B 1063 167953 s1063 g167953 (by decide +kernel)
  have g19 := bT1 B 19 1063 s19 g1063 (by decide +kernel)
  exact bT3 B 5 79 19 s5 g79 g19 (by decide +kernel)

theorem k3517 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3517)) = 3 * 3517) : False := by  -- q = 3517: 7 divides 16981+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 61820597325836315556096161 (3 * 3517) pr_61820597325836315556096161 (by decide +kernel) (by decide +kernel) hd
  have g16981 := bT1 B 16981 61820597325836315556096161 s16981 gB0 (by decide +kernel)
  exact bT3 B 7 16981 83 s7 g16981 (bg83 B) (by decide +kernel)

theorem k3527 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3527)) = 3 * 3527) : False := by  -- q = 3527: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g21163 := bT2 B 21163 (3 * 3527) s21163 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 21163 s13 g21163 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k3529 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3529)) = 3 * 3529) : False := by  -- q = 3529: 13^2 divides P13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 6734406876937 (3 * 3529) pr_6734406876937 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 13 6734406876937 s13 gB0 (by decide +kernel)

theorem k3539 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3539)) = 3 * 3539) : False := by  -- q = 3539: 17 divides 67+1 and P33+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 400452613505337677439783420844969 (3 * 3539) pr_400452613505337677439783420844969 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 400452613505337677439783420844969 s17 (bg67 B) gB0 (by decide +kernel)

theorem k3541 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3541)) = 3 * 3541) : False := by  -- q = 3541: 5 divides 19+1 and 1009+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 167174915857 (3 * 3541) pr_167174915857 (by decide +kernel) (by decide +kernel) hd
  have g19 := bT1 B 19 167174915857 s19 gB0 (by decide +kernel)
  have g1009 := bT1 B 1009 167174915857 s1009 gB0 (by decide +kernel)
  exact bT3 B 5 19 1009 s5 g19 g1009 (by decide +kernel)

theorem k3557 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3557)) = 3 * 3557) : False := by  -- q = 3557: 83 divides 331+1 and 81671+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g468954881 := bT2 B 468954881 (3 * 3557) pr_468954881 (by decide +kernel) (by decide +kernel) hd
  have g81671 := bT1 B 81671 468954881 s81671 g468954881 (by decide +kernel)
  exact bT3 B 83 331 81671 s83 (bg331 B) g81671 (by decide +kernel)

theorem k3559 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3559)) = 3 * 3559) : False := by  -- q = 3559: 5^2 divides P17+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 13923556536966049 (3 * 3559) pr_13923556536966049 (by decide +kernel) (by decide +kernel) hd
  exact bT6 B 5 13923556536966049 s5 gB0 (by decide +kernel)

theorem k3571 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3571)) = 3 * 3571) : False := by  -- q = 3571: 5 divides 419+1 and 3739+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 1074345998723 (3 * 3571) pr_1074345998723 (by decide +kernel) (by decide +kernel) hd
  have g419 := bT1 B 419 1074345998723 s419 gB0 (by decide +kernel)
  have g3739 := bT1 B 3739 1074345998723 s3739 gB0 (by decide +kernel)
  exact bT3 B 5 419 3739 s5 g419 g3739 (by decide +kernel)

theorem k3607 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3607)) = 3 * 3607) : False := by  -- q = 3607: 7 divides 173137+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g173137 := bT2 B 173137 (3 * 3607) pr_173137 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 173137 83 s7 g173137 (bg83 B) (by decide +kernel)

theorem k3613 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3613)) = 3 * 3613) : False := by  -- q = 3613: 7 divides 13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g758731 := bT2 B 758731 (3 * 3613) pr_758731 (by decide +kernel) (by decide +kernel) hd
  have g13 := bT1 B 13 758731 s13 g758731 (by decide +kernel)
  exact bT3 B 7 13 83 s7 g13 (bg83 B) (by decide +kernel)

theorem k3617 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3617)) = 3 * 3617) : False := by  -- q = 3617: 7 divides 1847+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g173617 := bT2 B 173617 (3 * 3617) pr_173617 (by decide +kernel) (by decide +kernel) hd
  have g1847 := bT1 B 1847 173617 s1847 g173617 (by decide +kernel)
  exact bT3 B 7 1847 83 s7 g1847 (bg83 B) (by decide +kernel)

theorem k3623 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3623)) = 3 * 3623) : False := by  -- q = 3623: 17 divides 67+1 and 1087+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g21739 := bT2 B 21739 (3 * 3623) s21739 (by decide +kernel) (by decide +kernel) hd
  have g1087 := bT1 B 1087 21739 s1087 g21739 (by decide +kernel)
  exact bT3 B 17 67 1087 s17 (bg67 B) g1087 (by decide +kernel)

theorem k3637 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3637)) = 3 * 3637) : False := by  -- q = 3637: 7 divides 240043+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g240043 := bT2 B 240043 (3 * 3637) pr_240043 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 240043 83 s7 g240043 (bg83 B) (by decide +kernel)

theorem k3677 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3677)) = 3 * 3677) : False := by  -- q = 3677: 31 divides 95603+1 and 274804273+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g95603 := bT2 B 95603 (3 * 3677) s95603 (by decide +kernel) (by decide +kernel) hd
  have g274804273 := bT2 B 274804273 (3 * 3677) pr_274804273 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 31 95603 274804273 s31 g95603 g274804273 (by decide +kernel)

theorem k3697 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3697)) = 3 * 3697) : False := by  -- q = 3697: 7 divides P15+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 195511012969243 (3 * 3697) pr_195511012969243 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 195511012969243 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem k3701 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3701)) = 3 * 3701) : False := by  -- q = 3701: 17 divides 67+1 and P17+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 30073060607559451 (3 * 3701) pr_30073060607559451 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 17 67 30073060607559451 s17 (bg67 B) gB0 (by decide +kernel)

theorem k3719 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3719)) = 3 * 3719) : False := by  -- q = 3719: 7 divides 83+1 and 3605881+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g86541131 := bT2 B 86541131 (3 * 3719) pr_86541131 (by decide +kernel) (by decide +kernel) hd
  have g7211761 := bT1 B 7211761 86541131 pr_7211761 g86541131 (by decide +kernel)
  have g3605881 := bT1 B 3605881 7211761 pr_3605881 g7211761 (by decide +kernel)
  exact bT3 B 7 83 3605881 s7 (bg83 B) g3605881 (by decide +kernel)

theorem k3733 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3733)) = 3 * 3733) : False := by  -- q = 3733: 7 divides 83+1 and 13+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g425563 := bT2 B 425563 (3 * 3733) pr_425563 (by decide +kernel) (by decide +kernel) hd
  have g106391 := bT1 B 106391 425563 pr_106391 g425563 (by decide +kernel)
  have g13 := bT1 B 13 106391 s13 g106391 (by decide +kernel)
  exact bT3 B 7 83 13 s7 (bg83 B) g13 (by decide +kernel)

theorem k3739 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3739)) = 3 * 3739) : False := by  -- q = 3739: 7 divides 87751+1 and 217517+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 5423360634619777 (3 * 3739) pr_5423360634619777 (by decide +kernel) (by decide +kernel) hd
  have g87751 := bT1 B 87751 5423360634619777 s87751 gB0 (by decide +kernel)
  have g217517 := bT1 B 217517 5423360634619777 pr_217517 gB0 (by decide +kernel)
  exact bT3 B 7 87751 217517 s7 g87751 g217517 (by decide +kernel)

theorem k3767 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3767)) = 3 * 3767) : False := by  -- q = 3767: 5^2 divides 199+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g2463619 := bT2 B 2463619 (3 * 3767) pr_2463619 (by decide +kernel) (by decide +kernel) hd
  have g199 := bT1 B 199 2463619 s199 g2463619 (by decide +kernel)
  exact bT6 B 5 199 s5 g199 (by decide +kernel)

theorem k3779 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3779)) = 3 * 3779) : False := by  -- q = 3779: 67 divides 3^11+1 and 1607+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have g68588851 := bT2 B 68588851 (3 * 3779) pr_68588851 (by decide +kernel) (by decide +kernel) hd
  have g745531 := bT1 B 745531 68588851 pr_745531 g68588851 (by decide +kernel)
  have g6427 := bT1 B 6427 745531 s6427 g745531 (by decide +kernel)
  have g1607 := bT1 B 1607 6427 s1607 g6427 (by decide +kernel)
  exact bT8 B 67 1607 s67 g1607 (by decide +kernel)

theorem k3793 {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h : m % (2 * (3 * 3793)) = 3 * 3793) : False := by  -- q = 3793: 7 divides P13+1 and 83+1
  have hd := two_pow_add_one_dvd_of_odd_mul h
  have gB0 := bT2 B 4038525418843 (3 * 3793) pr_4038525418843 (by decide +kernel) (by decide +kernel) hd
  exact bT3 B 7 4038525418843 83 s7 gB0 (bg83 B) (by decide +kernel)

theorem fc {Q : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : Q a) (t : ∀ x ∈ l, Q x) : ∀ x ∈ a :: l, Q x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t x hx

theorem fn {Q : ℕ → Prop} : ∀ x ∈ ([] : List ℕ), Q x := by
  intro x hx
  cases hx

set_option maxRecDepth 100000 in
theorem kill_all {m : ℕ} {P : Finset ℕ} (B : Bal m P) (h3P : 3 ∉ P) :
    ∀ q ∈ ([409, 503, 613, 619, 701, 739, 811, 827, 863, 953, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1117, 1123, 1129, 1187, 1201, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1553, 1583, 1597, 1601, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2251, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2377, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2551, 2557, 2591, 2593, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3407, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613, 3617, 3623, 3637, 3677, 3697, 3701, 3719, 3733, 3739, 3767, 3779, 3793] : List ℕ), m % (2 * (3 * q)) ≠ 3 * q :=
  fc (Q := fun q => m % (2 * (3 * q)) ≠ 3 * q) (k409 B) (fc (k503 B) (fc (k613 B) (fc (k619 B) (fc (k701 B) (fc (k739 B) (fc (k811 B) (fc (k827 B) (fc (k863 B) (fc (k953 B) (fc (k1019 B) (fc (k1031 B) (fc (k1033 B) (fc (k1051 B) (fc (k1061 B) (fc (k1063 B) (fc (k1069 B) (fc (k1087 B) (fc (k1091 B) (fc (k1117 B) (fc (k1123 B) (fc (k1129 B) (fc (k1187 B) (fc (k1201 B) (fc (k1213 B) (fc (k1217 B) (fc (k1231 B) (fc (k1259 B) (fc (k1291 B) (fc (k1297 B) (fc (k1301 B) (fc (k1303 B) (fc (k1321 B) (fc (k1373 B) (fc (k1381 B) (fc (k1409 B) (fc (k1429 B) (fc (k1433 B) (fc (k1447 B) (fc (k1453 B) (fc (k1459 B) (fc (k1471 B) (fc (k1489 B) (fc (k1531 B) (fc (k1543 B) (fc (k1549 B) (fc (k1553 B) (fc (k1583 B) (fc (k1597 B) (fc (k1601 B) (fc (k1607 B) (fc (k1619 B) (fc (k1637 B) (fc (k1657 B) (fc (k1663 B) (fc (k1693 B) (fc (k1697 B) (fc (k1709 B) (fc (k1723 B) (fc (k1741 B) (fc (k1747 B) (fc (k1753 B) (fc (k1777 B) (fc (k1783 B) (fc (k1787 B) (fc (k1801 B) (fc (k1811 B) (fc (k1831 B) (fc (k1847 B) (fc (k1861 B) (fc (k1867 B) (fc (k1873 B) (fc (k1877 B) (fc (k1879 B) (fc (k1901 B) (fc (k1907 B) (fc (k1913 B) (fc (k1931 B) (fc (k1951 B) (fc (k1993 B) (fc (k1997 B) (fc (k1999 B) (fc (k2003 B) (fc (k2011 B) (fc (k2039 B) (fc (k2053 B) (fc (k2063 B) (fc (k2083 B) (fc (k2087 B) (fc (k2089 B) (fc (k2111 B) (fc (k2113 B) (fc (k2131 B) (fc (k2137 B) (fc (k2143 B) (fc (k2161 B) (fc (k2179 B) (fc (k2207 B) (fc (k2213 B) (fc (k2251 B) (fc (k2267 B) (fc (k2281 B) (fc (k2287 B) (fc (k2297 B) (fc (k2309 B) (fc (k2311 B) (fc (k2351 B) (fc (k2371 B) (fc (k2377 B) (fc (k2389 B) (fc (k2411 B) (fc (k2417 B) (fc (k2423 B) (fc (k2437 B) (fc (k2459 B) (fc (k2467 B) (fc (k2473 B) (fc (k2521 B) (fc (k2531 B) (fc (k2539 B) (fc (k2551 B) (fc (k2557 B) (fc (k2591 B) (fc (k2593 B) (fc (k2617 B) (fc (k2621 B) (fc (k2633 B) (fc (k2657 B) (fc (k2659 B) (fc (k2663 B) (fc (k2671 B) (fc (k2677 B) (fc (k2683 B) (fc (k2687 B) (fc (k2713 B) (fc (k2729 B) (fc (k2731 B) (fc (k2749 B) (fc (k2767 B) (fc (k2777 B) (fc (k2789 B) (fc (kill2791 B.1 h3P B.2) (fc (k2797 B) (fc (k2801 B) (fc (k2803 B) (fc (k2833 B) (fc (k2843 B) (fc (k2857 B) (fc (k2861 B) (fc (k2879 B) (fc (k2887 B) (fc (k2897 B) (fc (k2909 B) (fc (k2917 B) (fc (k2963 B) (fc (k2969 B) (fc (k2971 B) (fc (k2999 B) (fc (k3001 B) (fc (k3011 B) (fc (k3019 B) (fc (k3023 B) (fc (k3041 B) (fc (k3049 B) (fc (k3079 B) (fc (k3083 B) (fc (k3109 B) (fc (k3119 B) (fc (k3163 B) (fc (k3181 B) (fc (k3187 B) (fc (k3229 B) (fc (k3251 B) (fc (k3257 B) (fc (k3259 B) (fc (k3271 B) (fc (k3299 B) (fc (k3301 B) (fc (k3313 B) (fc (k3319 B) (fc (k3343 B) (fc (k3359 B) (fc (k3391 B) (fc (k3407 B) (fc (k3433 B) (fc (k3461 B) (fc (k3463 B) (fc (k3467 B) (fc (k3469 B) (fc (k3499 B) (fc (k3517 B) (fc (k3527 B) (fc (k3529 B) (fc (k3539 B) (fc (k3541 B) (fc (k3557 B) (fc (k3559 B) (fc (k3571 B) (fc (k3607 B) (fc (k3613 B) (fc (k3617 B) (fc (k3623 B) (fc (k3637 B) (fc (k3677 B) (fc (k3697 B) (fc (k3701 B) (fc (k3719 B) (fc (k3733 B) (fc (k3739 B) (fc (k3767 B) (fc (k3779 B) (fc (k3793 B) fn)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end S13E1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he hodd hcls _ _ _ _ _ _ _ hK hx _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  obtain ⟨q, hq, hqd, hq3, hqle⟩ := hx
  have h3a : 3 ∣ padicValNat 2 n := by omega
  have hcop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hq3)
  have hdvd : 3 * q ∣ padicValNat 2 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3a hqd
  have hm := S13E1052.odd_mul_of_dvd hodd hdvd
  have t1 := S13E1052.kill_all (S13E1052.bal_mk hP E) h3P q (hK q hq hqd hq3 hqle)
  rw [ha] at t1
  exact t1 hm
