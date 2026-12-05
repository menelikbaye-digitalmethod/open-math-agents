import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2264, so 2^2264 + 1 divides 2^a + 1.
-- Forced simple primes of n: 11311 <- 21163672769 (prime factor of 2^2264 + 1); 83 <- 1327 <- 21163672769 (prime factor of 2^2264 + 1).
-- Contradiction: 7 divides both 11311 + 1 and 83 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_21163672769 : Nat.Prime 21163672769 := by
  refine lucas_primality 21163672769 (3 : ZMod 21163672769) ?_ (fun q hq hd => ?_)
  · rw [show 21163672769 - 1 = 21163672768 from by norm_num]
    reduce_mod_char
  · have e : 21163672769 - 1 = [2 ^ 6, 7 ^ 1, 79 ^ 1, 283 ^ 1, 2113 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21163672769 - 1) / 2 = 10581836384 from by norm_num]
      have h2 : (3 : ZMod 21163672769) ^ 10581836384 = ((21163672768 : ℕ) : ZMod 21163672769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21163672769 - 1) / 7 = 3023381824 from by norm_num]
      have h2 : (3 : ZMod 21163672769) ^ 3023381824 = ((14615472767 : ℕ) : ZMod 21163672769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21163672769 - 1) / 79 = 267894592 from by norm_num]
      have h2 : (3 : ZMod 21163672769) ^ 267894592 = ((9358363349 : ℕ) : ZMod 21163672769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21163672769 - 1) / 283 = 74783296 from by norm_num]
      have h2 : (3 : ZMod 21163672769) ^ 74783296 = ((12325355035 : ℕ) : ZMod 21163672769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21163672769 - 1) / 2113 = 10015936 from by norm_num]
      have h2 : (3 : ZMod 21163672769) ^ 10015936 = ((17718885487 : ℕ) : ZMod 21163672769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2264` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2264 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2264 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2264 = (2 ^ 200) ^ 11 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21163672769 : 21163672769 ∈ P :=
    S2 21163672769 prime_21163672769 (by norm_num) (hnz (by norm_num)) (R 21163672769 (by norm_num))
  have g11311 : 11311 ∈ P :=
    S1 11311 (by norm_num) (by norm_num) (hnz (by norm_num)) 21163672769 g21163672769 (by norm_num)
  have g1327 : 1327 ∈ P :=
    S1 1327 (by norm_num) (by norm_num) (hnz (by norm_num)) 21163672769 g21163672769 (by norm_num)
  have g83 : 83 ∈ P :=
    S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 1327 g1327 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11311 g11311 83 g83 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 2264) = 2264 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2264 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2264) hD)
