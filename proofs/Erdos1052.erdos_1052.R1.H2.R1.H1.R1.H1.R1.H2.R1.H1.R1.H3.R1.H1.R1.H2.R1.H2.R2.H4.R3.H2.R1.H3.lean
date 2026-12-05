import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2456, so 2^2456 + 1 divides 2^a + 1.
-- Forced simple primes of n: 2289009015169 (prime factor of 2^2456 + 1); 89 <- 95096321 (prime factor of 2^2456 + 1).
-- Contradiction: 5 divides both 2289009015169 + 1 and 89 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_2289009015169 : Nat.Prime 2289009015169 := by
  refine lucas_primality 2289009015169 (13 : ZMod 2289009015169) ?_ (fun q hq hd => ?_)
  · rw [show 2289009015169 - 1 = 2289009015168 from by norm_num]
    reduce_mod_char
  · have e : 2289009015169 - 1 = [2 ^ 7, 3 ^ 1, 307 ^ 1, 1117 ^ 1, 17383 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2289009015169 - 1) / 2 = 1144504507584 from by norm_num]
      have h2 : (13 : ZMod 2289009015169) ^ 1144504507584 = ((2289009015168 : ℕ) : ZMod 2289009015169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2289009015169 - 1) / 3 = 763003005056 from by norm_num]
      have h2 : (13 : ZMod 2289009015169) ^ 763003005056 = ((885541001979 : ℕ) : ZMod 2289009015169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2289009015169 - 1) / 307 = 7456055424 from by norm_num]
      have h2 : (13 : ZMod 2289009015169) ^ 7456055424 = ((1432414037607 : ℕ) : ZMod 2289009015169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2289009015169 - 1) / 1117 = 2049247104 from by norm_num]
      have h2 : (13 : ZMod 2289009015169) ^ 2049247104 = ((1434509965595 : ℕ) : ZMod 2289009015169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2289009015169 - 1) / 17383 = 131680896 from by norm_num]
      have h2 : (13 : ZMod 2289009015169) ^ 131680896 = ((344551077113 : ℕ) : ZMod 2289009015169) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_95096321 : Nat.Prime 95096321 := by
  refine lucas_primality 95096321 (3 : ZMod 95096321) ?_ (fun q hq hd => ?_)
  · rw [show 95096321 - 1 = 95096320 from by norm_num]
    reduce_mod_char
  · have e : 95096321 - 1 = [2 ^ 9, 5 ^ 1, 11 ^ 2, 307 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95096321 - 1) / 2 = 47548160 from by norm_num]
      have h2 : (3 : ZMod 95096321) ^ 47548160 = ((95096320 : ℕ) : ZMod 95096321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95096321 - 1) / 5 = 19019264 from by norm_num]
      have h2 : (3 : ZMod 95096321) ^ 19019264 = ((8789945 : ℕ) : ZMod 95096321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95096321 - 1) / 11 = 8645120 from by norm_num]
      have h2 : (3 : ZMod 95096321) ^ 8645120 = ((47788102 : ℕ) : ZMod 95096321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95096321 - 1) / 307 = 309760 from by norm_num]
      have h2 : (3 : ZMod 95096321) ^ 309760 = ((20608186 : ℕ) : ZMod 95096321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2456` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2456 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2456 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2456 = (2 ^ 200) ^ 12 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2289009015169 : 2289009015169 ∈ P :=
    S2 2289009015169 prime_2289009015169 (by norm_num) (hnz (by norm_num)) (R 2289009015169 (by norm_num))
  have g95096321 : 95096321 ∈ P :=
    S2 95096321 prime_95096321 (by norm_num) (hnz (by norm_num)) (R 95096321 (by norm_num))
  have g89 : 89 ∈ P :=
    S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 95096321 g95096321 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2289009015169 g2289009015169 89 g89 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H2_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 2456) = 2456 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2456 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2456) hD)
