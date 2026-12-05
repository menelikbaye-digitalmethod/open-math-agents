import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.R1
-- The class is empty, so A = 0 works: a mod 862 = 431, so a is an odd multiple of 431, so 2^431 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1807447391779 (prime factor of 2^431 + 1); 37452571239931 (prime factor of 2^431 + 1); 859 <- 37452571239931 (859 divides 37452571239931 + 1).
-- Contradiction: 5 divides both 1807447391779 + 1 and 859 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_1807447391779 : Nat.Prime 1807447391779 := by
  refine lucas_primality 1807447391779 (15 : ZMod 1807447391779) ?_ (fun q hq hd => ?_)
  · rw [show 1807447391779 - 1 = 1807447391778 from by norm_num]
    reduce_mod_char
  · have e : 1807447391779 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 71 ^ 1, 313 ^ 1, 431 ^ 1, 4493 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 2 = 903723695889 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 903723695889 = ((1807447391778 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 3 = 602482463926 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 602482463926 = ((766205195307 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 7 = 258206770254 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 258206770254 = ((1468309492770 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 71 = 25457005518 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 25457005518 = ((1629217136525 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 313 = 5774592306 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 5774592306 = ((22243939144 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 431 = 4193613438 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 4193613438 = ((1242177055346 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1807447391779 - 1) / 4493 = 402280746 from by norm_num]
      have h2 : (15 : ZMod 1807447391779) ^ 402280746 = ((1790914107984 : ℕ) : ZMod 1807447391779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_37452571239931 : Nat.Prime 37452571239931 := by
  refine lucas_primality 37452571239931 (3 : ZMod 37452571239931) ?_ (fun q hq hd => ?_)
  · rw [show 37452571239931 - 1 = 37452571239930 from by norm_num]
    reduce_mod_char
  · have e : 37452571239931 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 7 ^ 2, 11 ^ 1, 211 ^ 1, 431 ^ 1, 25469 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 2 = 18726285619965 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 18726285619965 = ((37452571239930 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 3 = 12484190413310 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 12484190413310 = ((22162211610019 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 5 = 7490514247986 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 7490514247986 = ((21575324213146 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 7 = 5350367319990 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 5350367319990 = ((15185452871492 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 11 = 3404779203630 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 3404779203630 = ((20691070315855 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 211 = 177500337630 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 177500337630 = ((18039431208837 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 431 = 86896917030 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 86896917030 = ((27959237888340 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37452571239931 - 1) / 25469 = 1470515970 from by norm_num]
      have h2 : (3 : ZMod 37452571239931) ^ 1470515970 = ((4416996620142 : ℕ) : ZMod 37452571239931) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `431` when a power of `3` is the only repeated odd prime power. -/
theorem k_d431 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 431 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 431 = (2 ^ 200) ^ 2 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 31 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1807447391779 : 1807447391779 ∈ P :=
    S2 1807447391779 prime_1807447391779 (by norm_num) (hnz (by norm_num)) (R 1807447391779 (by norm_num))
  have g37452571239931 : 37452571239931 ∈ P :=
    S2 37452571239931 prime_37452571239931 (by norm_num) (hnz (by norm_num)) (R 37452571239931 (by norm_num))
  have g859 : 859 ∈ P :=
    S1 859 (by norm_num) (by norm_num) (hnz (by norm_num)) 37452571239931 g37452571239931 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1807447391779 g1807447391779 859 g859 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 x6 x7 hc8 x9 hc10 x11 x12 x13 x14 x15 x16 x17 x18 x19 => ?_⟩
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
  have hD : n.factorization 2 % (2 * 431) = 431 := by
    rw [ha, show 2 * 431 = 862 by norm_num]
    exact hc8
  exact OMA.Helpers.k_d431 hP E (two_pow_add_one_dvd_of_odd_mul (d := 431) hD)
