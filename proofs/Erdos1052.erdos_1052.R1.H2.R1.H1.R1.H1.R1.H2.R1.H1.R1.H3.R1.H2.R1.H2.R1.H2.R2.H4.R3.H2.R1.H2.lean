import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2168, so 2^2168 + 1 divides 2^a + 1.
-- Forced simple primes of n: 24403009 (prime factor of 2^2168 + 1); 29 <- 731920514270015831393 (prime factor of 2^2168 + 1).
-- Contradiction: 5 divides both 24403009 + 1 and 29 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_63134083 : Nat.Prime 63134083 := by
  refine lucas_primality 63134083 (5 : ZMod 63134083) ?_ (fun q hq hd => ?_)
  · rw [show 63134083 - 1 = 63134082 from by norm_num]
    reduce_mod_char
  · have e : 63134083 - 1 = [2 ^ 1, 3 ^ 2, 11 ^ 1, 419 ^ 1, 761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63134083 - 1) / 2 = 31567041 from by norm_num]
      have h2 : (5 : ZMod 63134083) ^ 31567041 = ((63134082 : ℕ) : ZMod 63134083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63134083 - 1) / 3 = 21044694 from by norm_num]
      have h2 : (5 : ZMod 63134083) ^ 21044694 = ((50354155 : ℕ) : ZMod 63134083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63134083 - 1) / 11 = 5739462 from by norm_num]
      have h2 : (5 : ZMod 63134083) ^ 5739462 = ((25446960 : ℕ) : ZMod 63134083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63134083 - 1) / 419 = 150678 from by norm_num]
      have h2 : (5 : ZMod 63134083) ^ 150678 = ((25604260 : ℕ) : ZMod 63134083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (63134083 - 1) / 761 = 82962 from by norm_num]
      have h2 : (5 : ZMod 63134083) ^ 82962 = ((34419666 : ℕ) : ZMod 63134083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1894022491 : Nat.Prime 1894022491 := by
  refine lucas_primality 1894022491 (2 : ZMod 1894022491) ?_ (fun q hq hd => ?_)
  · rw [show 1894022491 - 1 = 1894022490 from by norm_num]
    reduce_mod_char
  · have e : 1894022491 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 63134083 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1894022491 - 1) / 2 = 947011245 from by norm_num]
      have h2 : (2 : ZMod 1894022491) ^ 947011245 = ((1894022490 : ℕ) : ZMod 1894022491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1894022491 - 1) / 3 = 631340830 from by norm_num]
      have h2 : (2 : ZMod 1894022491) ^ 631340830 = ((960602514 : ℕ) : ZMod 1894022491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1894022491 - 1) / 5 = 378804498 from by norm_num]
      have h2 : (2 : ZMod 1894022491) ^ 378804498 = ((499558373 : ℕ) : ZMod 1894022491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_63134083).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1894022491 - 1) / 63134083 = 30 from by norm_num]
      have h2 : (2 : ZMod 1894022491) ^ 30 = ((1073741824 : ℕ) : ZMod 1894022491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_731920514270015831393 : Nat.Prime 731920514270015831393 := by
  refine lucas_primality 731920514270015831393 (3 : ZMod 731920514270015831393) ?_ (fun q hq hd => ?_)
  · rw [show 731920514270015831393 - 1 = 731920514270015831392 from by norm_num]
    reduce_mod_char
  · have e : 731920514270015831393 - 1 = [2 ^ 5, 17 ^ 1, 271 ^ 1, 2621263 ^ 1, 1894022491 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (731920514270015831393 - 1) / 2 = 365960257135007915696 from by norm_num]
      have h2 : (3 : ZMod 731920514270015831393) ^ 365960257135007915696 = ((731920514270015831392 : ℕ) : ZMod 731920514270015831393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (731920514270015831393 - 1) / 17 = 43054147898236225376 from by norm_num]
      have h2 : (3 : ZMod 731920514270015831393) ^ 43054147898236225376 = ((479089741756264625073 : ℕ) : ZMod 731920514270015831393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (731920514270015831393 - 1) / 271 = 2700813705793416352 from by norm_num]
      have h2 : (3 : ZMod 731920514270015831393) ^ 2700813705793416352 = ((630133016324399277235 : ℕ) : ZMod 731920514270015831393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (731920514270015831393 - 1) / 2621263 = 279224371713184 from by norm_num]
      have h2 : (3 : ZMod 731920514270015831393) ^ 279224371713184 = ((50384598452233950709 : ℕ) : ZMod 731920514270015831393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1894022491).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (731920514270015831393 - 1) / 1894022491 = 386437076512 from by norm_num]
      have h2 : (3 : ZMod 731920514270015831393) ^ 386437076512 = ((199949749152285983589 : ℕ) : ZMod 731920514270015831393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2168` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2168 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2168 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2168 = (2 ^ 200) ^ 10 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24403009 : 24403009 ∈ P :=
    S2 24403009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24403009 (by norm_num))
  have g731920514270015831393 : 731920514270015831393 ∈ P :=
    S2 731920514270015831393 prime_731920514270015831393 (by norm_num) (hnz (by norm_num)) (R 731920514270015831393 (by norm_num))
  have g29 : 29 ∈ P :=
    S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 731920514270015831393 g731920514270015831393 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24403009 g24403009 29 g29 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H2_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 2168) = 2168 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2168 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2168) hD)
