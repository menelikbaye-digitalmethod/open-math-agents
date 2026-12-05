import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1336, so 2^1336 + 1 divides 2^a + 1.
-- Forced simple primes of n: 109857033950628973150800380121227622775122904993 (prime factor of 2^1336 + 1).
-- Contradiction: 7 ^ 2 divides 109857033950628973150800380121227622775122904993 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_67878331813 : Nat.Prime 67878331813 := by
  refine lucas_primality 67878331813 (5 : ZMod 67878331813) ?_ (fun q hq hd => ?_)
  · rw [show 67878331813 - 1 = 67878331812 from by norm_num]
    reduce_mod_char
  · have e : 67878331813 - 1 = [2 ^ 2, 3 ^ 2, 137 ^ 1, 13762841 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67878331813 - 1) / 2 = 33939165906 from by norm_num]
      have h2 : (5 : ZMod 67878331813) ^ 33939165906 = ((67878331812 : ℕ) : ZMod 67878331813) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67878331813 - 1) / 3 = 22626110604 from by norm_num]
      have h2 : (5 : ZMod 67878331813) ^ 22626110604 = ((40923772427 : ℕ) : ZMod 67878331813) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67878331813 - 1) / 137 = 495462276 from by norm_num]
      have h2 : (5 : ZMod 67878331813) ^ 495462276 = ((2820675893 : ℕ) : ZMod 67878331813) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67878331813 - 1) / 13762841 = 4932 from by norm_num]
      have h2 : (5 : ZMod 67878331813) ^ 4932 = ((17649313437 : ℕ) : ZMod 67878331813) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1849934249 : Nat.Prime 1849934249 := by
  refine lucas_primality 1849934249 (3 : ZMod 1849934249) ?_ (fun q hq hd => ?_)
  · rw [show 1849934249 - 1 = 1849934248 from by norm_num]
    reduce_mod_char
  · have e : 1849934249 - 1 = [2 ^ 3, 199 ^ 1, 397 ^ 1, 2927 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1849934249 - 1) / 2 = 924967124 from by norm_num]
      have h2 : (3 : ZMod 1849934249) ^ 924967124 = ((1849934248 : ℕ) : ZMod 1849934249) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1849934249 - 1) / 199 = 9296152 from by norm_num]
      have h2 : (3 : ZMod 1849934249) ^ 9296152 = ((403676107 : ℕ) : ZMod 1849934249) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1849934249 - 1) / 397 = 4659784 from by norm_num]
      have h2 : (3 : ZMod 1849934249) ^ 4659784 = ((419149653 : ℕ) : ZMod 1849934249) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1849934249 - 1) / 2927 = 632024 from by norm_num]
      have h2 : (3 : ZMod 1849934249) ^ 632024 = ((950975379 : ℕ) : ZMod 1849934249) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_981444652784527 : Nat.Prime 981444652784527 := by
  refine lucas_primality 981444652784527 (5 : ZMod 981444652784527) ?_ (fun q hq hd => ?_)
  · rw [show 981444652784527 - 1 = 981444652784526 from by norm_num]
    reduce_mod_char
  · have e : 981444652784527 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 937 ^ 1, 48989 ^ 1, 509071 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 2 = 490722326392263 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 490722326392263 = ((981444652784526 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 3 = 327148217594842 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 327148217594842 = ((20042127677518 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 7 = 140206378969218 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 140206378969218 = ((787774634848935 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 937 = 1047432927198 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 1047432927198 = ((645469402985691 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 48989 = 20033980134 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 20033980134 = ((260671831641508 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981444652784527 - 1) / 509071 = 1927913106 from by norm_num]
      have h2 : (5 : ZMod 981444652784527) ^ 1927913106 = ((737396409099983 : ℕ) : ZMod 981444652784527) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 := by
  refine lucas_primality 128272710617725286334033004951 (3 : ZMod 128272710617725286334033004951) ?_ (fun q hq hd => ?_)
  · rw [show 128272710617725286334033004951 - 1 = 128272710617725286334033004950 from by norm_num]
    reduce_mod_char
  · have e : 128272710617725286334033004951 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 2, 157 ^ 1, 1849934249 ^ 1, 981444652784527 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 2 = 64136355308862643167016502475 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 64136355308862643167016502475 = ((128272710617725286334033004950 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 3 = 42757570205908428778011001650 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 42757570205908428778011001650 = ((98990215291344777909626084381 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 5 = 25654542123545057266806600990 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 25654542123545057266806600990 = ((83885925636981021253902489431 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 157 = 817023634507804371554350350 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 817023634507804371554350350 = ((17110870842707281971848794915 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1849934249).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 1849934249 = 69339064719226832550 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 69339064719226832550 = ((25567219714238010474379134215 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_981444652784527).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (128272710617725286334033004951 - 1) / 981444652784527 = 130697854691850 from by norm_num]
      have h2 : (3 : ZMod 128272710617725286334033004951) ^ 130697854691850 = ((18316652768646154690608573810 : ℕ) : ZMod 128272710617725286334033004951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 := by
  refine lucas_primality 109857033950628973150800380121227622775122904993 (5 : ZMod 109857033950628973150800380121227622775122904993) ?_ (fun q hq hd => ?_)
  · rw [show 109857033950628973150800380121227622775122904993 - 1 = 109857033950628973150800380121227622775122904992 from by norm_num]
    reduce_mod_char
  · have e : 109857033950628973150800380121227622775122904993 - 1 = [2 ^ 5, 3 ^ 1, 167 ^ 1, 787 ^ 1, 67878331813 ^ 1, 128272710617725286334033004951 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 2 = 54928516975314486575400190060613811387561452496 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 54928516975314486575400190060613811387561452496 = ((109857033950628973150800380121227622775122904992 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 3 = 36619011316876324383600126707075874258374301664 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 36619011316876324383600126707075874258374301664 = ((426842675595444293935513780128156643766978168 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 167 = 657826550602568701501798683360644447755226976 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 657826550602568701501798683360644447755226976 = ((92565219014832441152877452434998910463959159130 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 787 = 139589623825449775286912808286185035292405216 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 139589623825449775286912808286185035292405216 = ((98985169278215445590461082574038793637976783416 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_67878331813).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 67878331813 = 1618440392042593599129179885539677984 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 1618440392042593599129179885539677984 = ((96289453265772380803025094209454377238743127625 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_128272710617725286334033004951).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (109857033950628973150800380121227622775122904993 - 1) / 128272710617725286334033004951 = 856433402097674592 from by norm_num]
      have h2 : (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 856433402097674592 = ((11247201498303246765263911390212605733934333786 : ℕ) : ZMod 109857033950628973150800380121227622775122904993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1336` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1336 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1336 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1336 = (2 ^ 200) ^ 6 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109857033950628973150800380121227622775122904993 : 109857033950628973150800380121227622775122904993 ∈ P :=
    S2 109857033950628973150800380121227622775122904993 prime_109857033950628973150800380121227622775122904993 (by norm_num) (hnz (by norm_num)) (R 109857033950628973150800380121227622775122904993 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109857033950628973150800380121227622775122904993 g109857033950628973150800380121227622775122904993 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1336) = 1336 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1336 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1336) hD)
