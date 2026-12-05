import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- The class is empty, so A = 0 works: a mod 1136 = 568, so a is an odd multiple of 568, so 2^568 + 1 divides 2^a + 1.
-- Forced simple primes of n: 14254355329 (prime factor of 2^568 + 1); 179 <- 14254355329 (179 divides 14254355329 + 1).
-- Contradiction: 5 divides both 14254355329 + 1 and 179 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_14254355329 : Nat.Prime 14254355329 := by
  refine lucas_primality 14254355329 (13 : ZMod 14254355329) ?_ (fun q hq hd => ?_)
  · rw [show 14254355329 - 1 = 14254355328 from by norm_num]
    reduce_mod_char
  · have e : 14254355329 - 1 = [2 ^ 7, 3 ^ 1, 71 ^ 1, 522827 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 2 = 7127177664 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 7127177664 = ((14254355328 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 3 = 4751451776 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 4751451776 = ((6219795169 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 71 = 200765568 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 200765568 = ((12313507476 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (14254355329 - 1) / 522827 = 27264 from by norm_num]
      have h2 : (13 : ZMod 14254355329) ^ 27264 = ((835828774 : ℕ) : ZMod 14254355329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `568` when a power of `3` is the only repeated odd prime power. -/
theorem k_d568 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 568 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 568 = (2 ^ 200) ^ 2 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14254355329 : 14254355329 ∈ P :=
    S2 14254355329 prime_14254355329 (by norm_num) (hnz (by norm_num)) (R 14254355329 (by norm_num))
  have g179 : 179 ∈ P :=
    S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 14254355329 g14254355329 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 14254355329 g14254355329 179 g179 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 x6 x7 hc8 x9 x10 x11 x12 => ?_⟩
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
  have hD : n.factorization 2 % (2 * 568) = 568 := by
    rw [ha, show 2 * 568 = 1136 by norm_num]
    exact hc8
  exact OMA.Helpers.k_d568 hP E (two_pow_add_one_dvd_of_odd_mul (d := 568) hD)
