import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H2.R1.H3.R1
-- The class is empty, so A = 0 works: a mod 538 = 269, so a is an odd multiple of 269, so 2^269 + 1 divides 2^a + 1.
-- Forced simple primes of n: 424255915796187428893811 (prime factor of 2^269 + 1); 13513 <- 424255915796187428893811 (13513 divides 424255915796187428893811 + 1).
-- Contradiction: 233 divides both 424255915796187428893811 + 1 and 13513 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_369054083513 : Nat.Prime 369054083513 := by
  refine lucas_primality 369054083513 (3 : ZMod 369054083513) ?_ (fun q hq hd => ?_)
  · rw [show 369054083513 - 1 = 369054083512 from by norm_num]
    reduce_mod_char
  · have e : 369054083513 - 1 = [2 ^ 3, 17 ^ 1, 643 ^ 1, 4220269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 2 = 184527041756 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 184527041756 = ((369054083512 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 17 = 21709063736 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 21709063736 = ((271010599587 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 643 = 573956584 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 573956584 = ((53075430438 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 4220269 = 87448 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 87448 = ((213836757029 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  refine lucas_primality 424255915796187428893811 (7 : ZMod 424255915796187428893811) ?_ (fun q hq hd => ?_)
  · rw [show 424255915796187428893811 - 1 = 424255915796187428893810 from by norm_num]
    reduce_mod_char
  · have e : 424255915796187428893811 - 1 = [2 ^ 1, 5 ^ 1, 13 ^ 1, 269 ^ 1, 32873221 ^ 1, 369054083513 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 2 = 212127957898093714446905 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 212127957898093714446905 = ((424255915796187428893810 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 5 = 84851183159237485778762 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 84851183159237485778762 = ((567580892332317598252 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 13 = 32635070445860571453370 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 32635070445860571453370 = ((392354055340458269836995 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 269 = 1577159538275789698490 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 1577159538275789698490 = ((424255915796187420505203 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 32873221 = 12905821300449610 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 12905821300449610 = ((269965585924723862185407 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_369054083513).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 369054083513 = 1149576538370 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 1149576538370 = ((178188638043881412347579 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `269` when a power of `3` is the only repeated odd prime power. -/
theorem k_d269 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 269 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 269 = (2 ^ 200) ^ 1 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 69 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g424255915796187428893811 : 424255915796187428893811 ∈ P :=
    S2 424255915796187428893811 prime_424255915796187428893811 (by norm_num) (hnz (by norm_num)) (R 424255915796187428893811 (by norm_num))
  have g13513 : 13513 ∈ P :=
    S1 13513 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 g424255915796187428893811 (by norm_num)
  exact absurd (S3 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 g424255915796187428893811 13513 g13513 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H2_R1_H3_R1.H1 := by
  refine ⟨0, fun n h hiff x2 x3 x4 hc5 x6 x7 x8 x9 x10 x11 x12 x13 => ?_⟩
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
  have hD : n.factorization 2 % (2 * 269) = 269 := by
    rw [ha, show 2 * 269 = 538 by norm_num]
    exact hc5
  exact OMA.Helpers.k_d269 hP E (two_pow_add_one_dvd_of_odd_mul (d := 269) hD)
