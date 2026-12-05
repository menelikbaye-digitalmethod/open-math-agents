import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3
import Mathlib

section RedScope
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1
-- Credit: @ReSparkOS
--
-- The step says: a = padicValNat 2 n is bounded for unitary perfect n whose only repeated odd prime
-- is 3, when a = 8k mod 16k for one of k = 401, 347, 359, 367.
-- This reduction splits it into its classes, one hypothesis per k (a an odd multiple of 3208, 2776, 2872, 2936).
-- In the class of k, 2^(8k) + 1 divides 2^a + 1, and each class has its own obstruction, which uses
-- only prime factors of 2^(8k) + 1 (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 401): forced primes 16913794860353 (prime factor of 2^3208 + 1); contradiction: 7 ^ 2 divides 16913794860353 + 1.
--   H(k = 347): forced primes 199 <- 48953 <- 5316192419977633 (prime factor of 2^2776 + 1); contradiction: 5 ^ 2 divides 199 + 1.
--   H(k = 359): forced primes 11489 (prime factor of 2^2872 + 1); 29 <- 38134973197753921 (prime factor of 2^2872 + 1); contradiction: 5 divides both 11489 + 1 and 29 + 1.
--   H(k = 367): forced primes 269259496138438753 (prime factor of 2^2936 + 1); contradiction: 13 ^ 2 divides 269259496138438753 + 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3208 mod 6416. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 6416 = 3208 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 2776 mod 5552. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 5552 = 2776 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 2872 mod 5744. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 5744 = 2872 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 2936 mod 5872. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 5872 = 2936 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 ⟨k, hk, hc⟩ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have := h1 n x0 x1 (by omega)
    omega
  · have := h2 n x0 x1 (by omega)
    omega
  · have := h3 n x0 x1 (by omega)
    omega
  · have := h4 n x0 x1 (by omega)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1
end RedScope

namespace ChildH1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3208, so 2^3208 + 1 divides 2^a + 1.
-- Forced simple primes of n: 16913794860353 (prime factor of 2^3208 + 1).
-- Contradiction: 7 ^ 2 divides 16913794860353 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_50695961 : Nat.Prime 50695961 := by
  refine lucas_primality 50695961 (6 : ZMod 50695961) ?_ (fun q hq hd => ?_)
  · rw [show 50695961 - 1 = 50695960 from by norm_num]
    reduce_mod_char
  · have e : 50695961 - 1 = [2 ^ 3, 5 ^ 1, 7 ^ 1, 331 ^ 1, 547 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50695961 - 1) / 2 = 25347980 from by norm_num]
      have h2 : (6 : ZMod 50695961) ^ 25347980 = ((50695960 : ℕ) : ZMod 50695961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50695961 - 1) / 5 = 10139192 from by norm_num]
      have h2 : (6 : ZMod 50695961) ^ 10139192 = ((50111605 : ℕ) : ZMod 50695961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50695961 - 1) / 7 = 7242280 from by norm_num]
      have h2 : (6 : ZMod 50695961) ^ 7242280 = ((42081210 : ℕ) : ZMod 50695961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50695961 - 1) / 331 = 153160 from by norm_num]
      have h2 : (6 : ZMod 50695961) ^ 153160 = ((32214665 : ℕ) : ZMod 50695961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50695961 - 1) / 547 = 92680 from by norm_num]
      have h2 : (6 : ZMod 50695961) ^ 92680 = ((32113829 : ℕ) : ZMod 50695961) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_16913794860353 : Nat.Prime 16913794860353 := by
  refine lucas_primality 16913794860353 (3 : ZMod 16913794860353) ?_ (fun q hq hd => ?_)
  · rw [show 16913794860353 - 1 = 16913794860352 from by norm_num]
    reduce_mod_char
  · have e : 16913794860353 - 1 = [2 ^ 6, 13 ^ 1, 401 ^ 1, 50695961 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16913794860353 - 1) / 2 = 8456897430176 from by norm_num]
      have h2 : (3 : ZMod 16913794860353) ^ 8456897430176 = ((16913794860352 : ℕ) : ZMod 16913794860353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16913794860353 - 1) / 13 = 1301061143104 from by norm_num]
      have h2 : (3 : ZMod 16913794860353) ^ 1301061143104 = ((9439517595625 : ℕ) : ZMod 16913794860353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16913794860353 - 1) / 401 = 42179039552 from by norm_num]
      have h2 : (3 : ZMod 16913794860353) ^ 42179039552 = ((7483506956592 : ℕ) : ZMod 16913794860353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_50695961).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16913794860353 - 1) / 50695961 = 333632 from by norm_num]
      have h2 : (3 : ZMod 16913794860353) ^ 333632 = ((4973930816099 : ℕ) : ZMod 16913794860353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3208` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3208 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3208 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3208 = (2 ^ 200) ^ 16 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16913794860353 : 16913794860353 ∈ P :=
    S2 16913794860353 prime_16913794860353 (by norm_num) (hnz (by norm_num)) (R 16913794860353 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 16913794860353 g16913794860353 (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 3208) = 3208 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3208 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3208) hD)
end ChildH1

namespace ChildH2
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2776, so 2^2776 + 1 divides 2^a + 1.
-- Forced simple primes of n: 199 <- 48953 <- 5316192419977633 (prime factor of 2^2776 + 1).
-- Contradiction: 5 ^ 2 divides 199 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_5316192419977633 : Nat.Prime 5316192419977633 := by
  refine lucas_primality 5316192419977633 (5 : ZMod 5316192419977633) ?_ (fun q hq hd => ?_)
  · rw [show 5316192419977633 - 1 = 5316192419977632 from by norm_num]
    reduce_mod_char
  · have e : 5316192419977633 - 1 = [2 ^ 5, 3 ^ 1, 41 ^ 1, 347 ^ 1, 709 ^ 1, 1009 ^ 1, 5441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 2 = 2658096209988816 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 2658096209988816 = ((5316192419977632 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 3 = 1772064139992544 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 1772064139992544 = ((902442951554924 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 41 = 129663229755552 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 129663229755552 = ((3275437257245793 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 347 = 15320439250656 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 15320439250656 = ((2698411418713221 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 709 = 7498155740448 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 7498155740448 = ((2305806829866545 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 1009 = 5268773458848 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 5268773458848 = ((182251946207850 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5316192419977633 - 1) / 5441 = 977061646752 from by norm_num]
      have h2 : (5 : ZMod 5316192419977633) ^ 977061646752 = ((4687575345113969 : ℕ) : ZMod 5316192419977633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2776` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2776 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2776 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2776 = (2 ^ 200) ^ 13 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5316192419977633 : 5316192419977633 ∈ P :=
    S2 5316192419977633 prime_5316192419977633 (by norm_num) (hnz (by norm_num)) (R 5316192419977633 (by norm_num))
  have g48953 : 48953 ∈ P :=
    S1 48953 (by norm_num) (by norm_num) (hnz (by norm_num)) 5316192419977633 g5316192419977633 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 48953 g48953 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2776) = 2776 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2776 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2776) hD)
end ChildH2

namespace ChildH3
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2872, so 2^2872 + 1 divides 2^a + 1.
-- Forced simple primes of n: 11489 (prime factor of 2^2872 + 1); 29 <- 38134973197753921 (prime factor of 2^2872 + 1).
-- Contradiction: 5 divides both 11489 + 1 and 29 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_36883872251 : Nat.Prime 36883872251 := by
  refine lucas_primality 36883872251 (7 : ZMod 36883872251) ?_ (fun q hq hd => ?_)
  · rw [show 36883872251 - 1 = 36883872250 from by norm_num]
    reduce_mod_char
  · have e : 36883872251 - 1 = [2 ^ 1, 5 ^ 3, 1733 ^ 1, 85133 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (36883872251 - 1) / 2 = 18441936125 from by norm_num]
      have h2 : (7 : ZMod 36883872251) ^ 18441936125 = ((36883872250 : ℕ) : ZMod 36883872251) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (36883872251 - 1) / 5 = 7376774450 from by norm_num]
      have h2 : (7 : ZMod 36883872251) ^ 7376774450 = ((13864427292 : ℕ) : ZMod 36883872251) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (36883872251 - 1) / 1733 = 21283250 from by norm_num]
      have h2 : (7 : ZMod 36883872251) ^ 21283250 = ((17268529804 : ℕ) : ZMod 36883872251) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (36883872251 - 1) / 85133 = 433250 from by norm_num]
      have h2 : (7 : ZMod 36883872251) ^ 433250 = ((6456374184 : ℕ) : ZMod 36883872251) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_38134973197753921 : Nat.Prime 38134973197753921 := by
  refine lucas_primality 38134973197753921 (7 : ZMod 38134973197753921) ?_ (fun q hq hd => ?_)
  · rw [show 38134973197753921 - 1 = 38134973197753920 from by norm_num]
    reduce_mod_char
  · have e : 38134973197753921 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 1, 359 ^ 1, 36883872251 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38134973197753921 - 1) / 2 = 19067486598876960 from by norm_num]
      have h2 : (7 : ZMod 38134973197753921) ^ 19067486598876960 = ((38134973197753920 : ℕ) : ZMod 38134973197753921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38134973197753921 - 1) / 3 = 12711657732584640 from by norm_num]
      have h2 : (7 : ZMod 38134973197753921) ^ 12711657732584640 = ((20677172310940007 : ℕ) : ZMod 38134973197753921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38134973197753921 - 1) / 5 = 7626994639550784 from by norm_num]
      have h2 : (7 : ZMod 38134973197753921) ^ 7626994639550784 = ((33172998044579931 : ℕ) : ZMod 38134973197753921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38134973197753921 - 1) / 359 = 106225552082880 from by norm_num]
      have h2 : (7 : ZMod 38134973197753921) ^ 106225552082880 = ((22932689304191773 : ℕ) : ZMod 38134973197753921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_36883872251).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38134973197753921 - 1) / 36883872251 = 1033920 from by norm_num]
      have h2 : (7 : ZMod 38134973197753921) ^ 1033920 = ((16062390957723645 : ℕ) : ZMod 38134973197753921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2872` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2872 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2872 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2872 = (2 ^ 200) ^ 14 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11489 : 11489 ∈ P :=
    S2 11489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11489 (by norm_num))
  have g38134973197753921 : 38134973197753921 ∈ P :=
    S2 38134973197753921 prime_38134973197753921 (by norm_num) (hnz (by norm_num)) (R 38134973197753921 (by norm_num))
  have g29 : 29 ∈ P :=
    S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 38134973197753921 g38134973197753921 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 11489 g11489 29 g29 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2872) = 2872 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2872 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2872) hD)
end ChildH3

namespace ChildH4
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2936, so 2^2936 + 1 divides 2^a + 1.
-- Forced simple primes of n: 269259496138438753 (prime factor of 2^2936 + 1).
-- Contradiction: 13 ^ 2 divides 269259496138438753 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_269259496138438753 : Nat.Prime 269259496138438753 := by
  refine lucas_primality 269259496138438753 (11 : ZMod 269259496138438753) ?_ (fun q hq hd => ?_)
  · rw [show 269259496138438753 - 1 = 269259496138438752 from by norm_num]
    reduce_mod_char
  · have e : 269259496138438753 - 1 = [2 ^ 5, 3 ^ 1, 47 ^ 1, 367 ^ 1, 76961 ^ 1, 2112833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 2 = 134629748069219376 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 134629748069219376 = ((269259496138438752 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 3 = 89753165379479584 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 89753165379479584 = ((12077872101570069 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 47 = 5728925449754016 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 5728925449754016 = ((91261349897531688 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 367 = 733677101194656 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 733677101194656 = ((208738574047158205 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 76961 = 3498648616032 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 3498648616032 = ((170695514787854802 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (269259496138438753 - 1) / 2112833 = 127440027744 from by norm_num]
      have h2 : (11 : ZMod 269259496138438753) ^ 127440027744 = ((92893990102417394 : ℕ) : ZMod 269259496138438753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2936` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2936 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2936 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2936 = (2 ^ 200) ^ 14 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g269259496138438753 : 269259496138438753 ∈ P :=
    S2 269259496138438753 prime_269259496138438753 (by norm_num) (hnz (by norm_num)) (R 269259496138438753 (by norm_num))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 269259496138438753 g269259496138438753 (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.H4 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2936) = 2936 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2936 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2936) hD)
end ChildH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution ChildH4.solution
