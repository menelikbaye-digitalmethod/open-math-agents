import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3464, so 2^3464 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1013 <- 4055443429141441 (prime factor of 2^3464 + 1).
-- Contradiction: 13 ^ 2 divides 1013 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_4055443429141441 : Nat.Prime 4055443429141441 := by
  refine lucas_primality 4055443429141441 (33 : ZMod 4055443429141441) ?_ (fun q hq hd => ?_)
  · rw [show 4055443429141441 - 1 = 4055443429141440 from by norm_num]
    reduce_mod_char
  · have e : 4055443429141441 - 1 = [2 ^ 6, 3 ^ 3, 5 ^ 1, 7 ^ 1, 73 ^ 1, 433 ^ 1, 2121367 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 2 = 2027721714570720 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 2027721714570720 = ((4055443429141440 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 3 = 1351814476380480 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 1351814476380480 = ((3043805035249569 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 5 = 811088685828288 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 811088685828288 = ((1008985297582946 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 7 = 579349061305920 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 579349061305920 = ((3589598177235617 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 73 = 55554019577280 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 55554019577280 = ((3621295159825569 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 433 = 9365920159680 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 9365920159680 = ((2906669478686150 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 2121367 = 1911712320 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 1911712320 = ((2414317195369566 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3464` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3464 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3464 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3464 = (2 ^ 200) ^ 17 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4055443429141441 : 4055443429141441 ∈ P :=
    S2 4055443429141441 prime_4055443429141441 (by norm_num) (hnz (by norm_num)) (R 4055443429141441 (by norm_num))
  have g1013 : 1013 ∈ P :=
    S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 4055443429141441 g4055443429141441 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 3464) = 3464 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3464 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3464) hD)
