import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H1.R1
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

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H1_R1.H3 := by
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
