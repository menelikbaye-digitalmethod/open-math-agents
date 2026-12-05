import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 632, so 2^632 + 1 divides 2^a + 1.
-- Forced simple primes of n: 13 <- 286297736737 (prime factor of 2^632 + 1); 2687 <- 59113 <- 11011451413 <- 286297736737 (prime factor of 2^632 + 1).
-- Contradiction: 7 divides both 13 + 1 and 2687 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine lucas_primality 286297736737 (7 : ZMod 286297736737) ?_ (fun q hq hd => ?_)
  · rw [show 286297736737 - 1 = 286297736736 from by norm_num]
    reduce_mod_char
  · have e : 286297736737 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 79 ^ 2, 43441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 2 = 143148868368 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 143148868368 = ((286297736736 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 3 = 95432578912 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 95432578912 = ((178026525535 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 11 = 26027066976 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 26027066976 = ((122434056610 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 79 = 3624021984 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 3624021984 = ((217095428881 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 43441 = 6590496 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 6590496 = ((180568610765 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11011451413 : Nat.Prime 11011451413 := by
  refine lucas_primality 11011451413 (11 : ZMod 11011451413) ?_ (fun q hq hd => ?_)
  · rw [show 11011451413 - 1 = 11011451412 from by norm_num]
    reduce_mod_char
  · have e : 11011451413 - 1 = [2 ^ 2, 3 ^ 1, 13 ^ 1, 17 ^ 2, 244243 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11011451413 - 1) / 2 = 5505725706 from by norm_num]
      have h2 : (11 : ZMod 11011451413) ^ 5505725706 = ((11011451412 : ℕ) : ZMod 11011451413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11011451413 - 1) / 3 = 3670483804 from by norm_num]
      have h2 : (11 : ZMod 11011451413) ^ 3670483804 = ((4496608492 : ℕ) : ZMod 11011451413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11011451413 - 1) / 13 = 847034724 from by norm_num]
      have h2 : (11 : ZMod 11011451413) ^ 847034724 = ((7403186821 : ℕ) : ZMod 11011451413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11011451413 - 1) / 17 = 647732436 from by norm_num]
      have h2 : (11 : ZMod 11011451413) ^ 647732436 = ((5212062716 : ℕ) : ZMod 11011451413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11011451413 - 1) / 244243 = 45084 from by norm_num]
      have h2 : (11 : ZMod 11011451413) ^ 45084 = ((9754320447 : ℕ) : ZMod 11011451413) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `632` when a power of `3` is the only repeated odd prime power. -/
theorem k_d632 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 632 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 632 = (2 ^ 200) ^ 3 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g286297736737 : 286297736737 ∈ P :=
    S2 286297736737 prime_286297736737 (by norm_num) (hnz (by norm_num)) (R 286297736737 (by norm_num))
  have g13 : 13 ∈ P :=
    S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 286297736737 g286297736737 (by norm_num)
  have g11011451413 : 11011451413 ∈ P :=
    S1 11011451413 prime_11011451413 (by norm_num) (hnz (by norm_num)) 286297736737 g286297736737 (by norm_num)
  have g59113 : 59113 ∈ P :=
    S1 59113 (by norm_num) (by norm_num) (hnz (by norm_num)) 11011451413 g11011451413 (by norm_num)
  have g2687 : 2687 ∈ P :=
    S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 59113 g59113 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2687 g2687 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 632) = 632 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d632 hP E (two_pow_add_one_dvd_of_odd_mul (d := 632) hD)
