import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H1.R1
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

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H1_R1.H1 := by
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
