import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R5.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R5.H1.R1.H1.R1
-- The class is empty, so A = 0 works: a mod 802 = 401, so a is an odd multiple of 401, so 2^401 + 1 divides 2^a + 1.
-- Forced simple primes of n: 18885983617 (prime factor of 2^401 + 1); 304612639 <- 18885983617 (304612639 divides 18885983617 + 1); 40507 <- 304612639 (40507 divides 304612639 + 1); 19 <- 40507 (19 divides 40507 + 1).
-- Contradiction: 5 divides both 304612639 + 1 and 19 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_18885983617 : Nat.Prime 18885983617 := by
  refine lucas_primality 18885983617 (15 : ZMod 18885983617) ?_ (fun q hq hd => ?_)
  · rw [show 18885983617 - 1 = 18885983616 from by norm_num]
    reduce_mod_char
  · have e : 18885983617 - 1 = [2 ^ 7, 3 ^ 2, 401 ^ 1, 40883 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 2 = 9442991808 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 9442991808 = ((18885983616 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 3 = 6295327872 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 6295327872 = ((55734618 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 401 = 47097216 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 47097216 = ((4096 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 40883 = 461952 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 461952 = ((16030710709 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_304612639 : Nat.Prime 304612639 := by
  refine lucas_primality 304612639 (7 : ZMod 304612639) ?_ (fun q hq hd => ?_)
  · rw [show 304612639 - 1 = 304612638 from by norm_num]
    reduce_mod_char
  · have e : 304612639 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 37 ^ 1, 124739 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 2 = 152306319 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 152306319 = ((304612638 : ℕ) : ZMod 304612639) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 3 = 101537546 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 101537546 = ((238655598 : ℕ) : ZMod 304612639) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 11 = 27692058 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 27692058 = ((207065366 : ℕ) : ZMod 304612639) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 37 = 8232774 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 8232774 = ((217112755 : ℕ) : ZMod 304612639) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 124739 = 2442 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 2442 = ((241874646 : ℕ) : ZMod 304612639) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `401` when a power of `3` is the only repeated odd prime power. -/
theorem k_d401 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 401 = (2 ^ 200) ^ 2 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 1 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18885983617 : 18885983617 ∈ P :=
    S2 18885983617 prime_18885983617 (by norm_num) (hnz (by norm_num)) (R 18885983617 (by norm_num))
  have g304612639 : 304612639 ∈ P :=
    S1 304612639 prime_304612639 (by norm_num) (hnz (by norm_num)) 18885983617 g18885983617 (by norm_num)
  have g40507 : 40507 ∈ P :=
    S1 40507 (by norm_num) (by norm_num) (hnz (by norm_num)) 304612639 g304612639 (by norm_num)
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 40507 g40507 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 304612639 g304612639 19 g19 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 hc6 x7 hc8 x9 x10 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 401) = 401 := by
    rw [ha, show 2 * 401 = 802 by norm_num]
    exact hc8
  exact OMA.Helpers.k_d401 hP E (two_pow_add_one_dvd_of_odd_mul (d := 401) hD)
