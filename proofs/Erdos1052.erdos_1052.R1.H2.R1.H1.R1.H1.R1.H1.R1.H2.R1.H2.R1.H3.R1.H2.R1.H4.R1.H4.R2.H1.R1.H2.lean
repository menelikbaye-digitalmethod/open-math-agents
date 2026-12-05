import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3688, so 2^3688 + 1 divides 2^a + 1.
-- Forced simple primes of n: 199 <- 397 <- 2047164423306703777 (prime factor of 2^3688 + 1).
-- Contradiction: 5 ^ 2 divides 199 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_15419110202057 : Nat.Prime 15419110202057 := by
  refine lucas_primality 15419110202057 (3 : ZMod 15419110202057) ?_ (fun q hq hd => ?_)
  · rw [show 15419110202057 - 1 = 15419110202056 from by norm_num]
    reduce_mod_char
  · have e : 15419110202057 - 1 = [2 ^ 3, 11 ^ 1, 6733 ^ 1, 26023639 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 2 = 7709555101028 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 7709555101028 = ((15419110202056 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 11 = 1401737291096 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 1401737291096 = ((2429294456856 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 6733 = 2290080232 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 2290080232 = ((12509395064778 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 26023639 = 592504 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 592504 = ((8463033114971 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2047164423306703777 : Nat.Prime 2047164423306703777 := by
  refine lucas_primality 2047164423306703777 (5 : ZMod 2047164423306703777) ?_ (fun q hq hd => ?_)
  · rw [show 2047164423306703777 - 1 = 2047164423306703776 from by norm_num]
    reduce_mod_char
  · have e : 2047164423306703777 - 1 = [2 ^ 5, 3 ^ 2, 461 ^ 1, 15419110202057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 2 = 1023582211653351888 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 1023582211653351888 = ((2047164423306703776 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 3 = 682388141102234592 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 682388141102234592 = ((275829078960387496 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 461 = 4440703738192416 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 4440703738192416 = ((1565922388609257336 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_15419110202057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 15419110202057 = 132768 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 132768 = ((79267636289624824 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3688` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3688 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3688 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3688 = (2 ^ 200) ^ 18 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2047164423306703777 : 2047164423306703777 ∈ P :=
    S2 2047164423306703777 prime_2047164423306703777 (by norm_num) (hnz (by norm_num)) (R 2047164423306703777 (by norm_num))
  have g397 : 397 ∈ P :=
    S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2047164423306703777 g2047164423306703777 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 3688) = 3688 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3688 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3688) hD)
